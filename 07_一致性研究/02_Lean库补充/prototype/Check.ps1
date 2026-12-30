param(
 [Parameter(Mandatory=$true,Position=0)][string]$Name,
 [string]$Version='4.36.0',
 [string]$Out='',
 [switch]$NoOlean
)
$ErrorActionPreference='Stop'
$PSNativeCommandUseErrorActionPreference=$false
Set-Location -LiteralPath $PSScriptRoot
$homeTask=Split-Path -Parent (Split-Path -Parent $PSScriptRoot)
$logroot=Join-Path $homeTask '04_验证与日志'
$dir=Join-Path $logroot 'runs'
if (!(Test-Path -LiteralPath $dir)) { New-Item -ItemType Directory -Path $dir | Out-Null }
$bin = if ($env:REINHARDT_LEAN_BIN) {
  $env:REINHARDT_LEAN_BIN
} else {
  Split-Path -Parent (Get-Command lean.exe -ErrorAction Stop).Source
}
$lean=Join-Path $bin 'lean.exe'
if (-not $Out) { $Out=Join-Path $logroot "oleans\$Version" }
if (!(Test-Path -LiteralPath $Out)) { New-Item -ItemType Directory -Path $Out -Force | Out-Null }
$env:LEAN_PATH=$Out
if($Version -eq '4.36.0'){
  if(-not $env:REINHARDT_LEAN_PATH){
    throw '请设置 REINHARDT_LEAN_PATH，指向 YesMetaZFC 构建后的 .lake/build/lib/lean 目录'
  }
  if(!(Test-Path -LiteralPath $env:REINHARDT_LEAN_PATH)){
    throw "REINHARDT_LEAN_PATH 不存在: $($env:REINHARDT_LEAN_PATH)"
  }
  $env:LEAN_PATH+=';'+$env:REINHARDT_LEAN_PATH
}
$source="$Name.lean"
$time=Get-Date
$tag=$time.ToString('yyyyMMdd-HHmmss-fff')
$log=Join-Path $dir "$tag-$Name-$Version.log"
$hash=(Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash
$flags=@('-DwarningAsError=true')
if(-not $NoOlean){ $flags+=@('-o',(Join-Path $Out "$Name.olean")) }
$flags+=$source
$path=$env:LEAN_PATH
$metadata=@("时间 $($time.ToString('o'))","工作目录 $PSScriptRoot","LEAN_PATH=$path","文件 $source SHA256=$hash","命令 & '$lean' $($flags -join ' ')")
$metadata | Set-Content -LiteralPath $log -Encoding utf8
$archive=Join-Path $logroot 'revisions'
if(!(Test-Path -LiteralPath $archive)){ New-Item -ItemType Directory -Path $archive | Out-Null }
$rev=Join-Path $archive "$Name-$hash.lean.txt"
if(!(Test-Path -LiteralPath $rev)){Copy-Item -LiteralPath $source -Destination $rev}
& $lean @flags 2>&1 | ForEach-Object {"$_"} | Tee-Object -FilePath $log -Append
$c=$LASTEXITCODE
"退出码 $c 结束时间 $((Get-Date).ToString('o'))" | Add-Content $log -Encoding utf8
if($c -eq 0 -and (Select-String -LiteralPath $log -Pattern 'sorryAx|Lean\.trustCompiler|ofReduceBool|Lean\.ofReduce|depends on axioms.*\baxiom\b' -Quiet)){ $c=91; "信任检查拒绝" | Add-Content $log }
(@($tag,$Name,$Version,$c,$hash,$log) -join [char]9) | Add-Content -LiteralPath (Join-Path $logroot 'check.tsv') -Encoding utf8
Write-Output "$tag $Name $Version exit=$c"
exit $c
