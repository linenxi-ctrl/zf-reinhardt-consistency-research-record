# 独立空输出目录，逐个解析本地 import。每项仍交给 Check.ps1 留存原始日志和源码。
$ErrorActionPreference='Stop'
Set-StrictMode -Version Latest
Set-Location -LiteralPath $PSScriptRoot
$logs=Join-Path (Split-Path -Parent (Split-Path -Parent $PSScriptRoot)) '04_验证与日志'
$tag=Get-Date -Format 'yyyyMMdd-HHmmss-fff'
$audit=Join-Path $logs "audit-$tag"
$out=Join-Path $audit 'oleans'
New-Item -ItemType Directory -Path $out | Out-Null
$leanBin = if ($env:REINHARDT_LEAN_BIN) {
  $env:REINHARDT_LEAN_BIN
} else {
  Split-Path -Parent (Get-Command lean.exe -ErrorAction Stop).Source
}
$lean=Join-Path $leanBin 'lean.exe'
$report=Join-Path $audit 'summary.log'
$axioms=Join-Path $audit 'axioms.txt'
"开始 $((Get-Date).ToString('o'))" | Set-Content -LiteralPath $report -Encoding utf8
& $lean --version | Add-Content -LiteralPath $report -Encoding utf8
Get-FileHash -LiteralPath $lean,'.\Check.ps1','.\BuildAll.ps1' -Algorithm SHA256 |
  Select-Object Path,Hash | Export-Csv (Join-Path $audit 'tools.csv') -Encoding utf8
$files=@(Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.lean' | Sort-Object Name)
$map=@{}
$deps=@{}
$hashes=@{}
$complete=@{}
$decls=0
$allow=@('propext','Classical.choice','Quot.sound')
foreach($file in $files) {
  $m=$file.BaseName
  $map[$m]=$file
  $hashes[$m]=(Get-FileHash -LiteralPath $file.FullName -Algorithm SHA256).Hash
  $raw=Get-Content -Raw -LiteralPath $file.FullName -Encoding utf8
  if ($raw -match '\b(sorry|admit|axiom|unsafe|native_decide|extern|sorryAx|implemented_by)\b') {
    throw "需审查 $m 的标记 $($Matches[1])"
  }
  if ($raw -notmatch '(?m)^\s*#print axioms\s+') {throw "$m 缺少公理输出"}
  $deps[$m]=@([regex]::Matches($raw,'(?m)^\s*import\s+([\w.]+)') | ForEach-Object {
    $d=$_.Groups[1].Value
    if($d -notmatch '^YesMetaZFC\.'){ $d }
  })
}
"检查 $($files.Count) 个源码，源码标记扫描通过。" | Add-Content -LiteralPath $report
"独立输出目录 $out" | Write-Output
$rows=[System.Collections.Generic.List[object]]::new()
while($complete.Count -lt $files.Count) {
  $before=$complete.Count
  foreach($file in $files) {
    $m=$file.BaseName
    if($complete.ContainsKey($m)){continue}
    if(@($deps[$m] | Where-Object { -not $complete.ContainsKey($_) }).Count -gt 0){continue}
    $result=@(& .\Check.ps1 $m -Out $out)
    $code=$LASTEXITCODE
    $result[-1] | Add-Content -LiteralPath $report
    if($code -ne 0){$result | Write-Output; throw "$m 失败 $code"}
    $stamp=($result[-1] -split ' ')[0]
    $path=Join-Path $logs "runs\$stamp-$m-4.36.0.log"
    $lines=Get-Content -LiteralPath $path -Encoding utf8
    if($lines -match 'sorryAx|trustCompiler|ofReduceBool|Lean\.ofReduce|warning:|error:'){throw "$path 输出需复核"}
    $count=0
    foreach($line in $lines){
      if($line -match "^(?:'[^']+' depends on axioms: \[(.*)\]|'[^']+' does not depend on any axioms)$"){
        if($Matches.ContainsKey(1)){
          foreach($dep in ($Matches[1] -split ',\s*')){
            if($allow -cnotcontains $dep){throw "未审计依赖 $dep 在 $m"}
          }
        }
        "$m  $line" | Add-Content -LiteralPath $axioms -Encoding utf8
        $count++
      }
    }
    $expected=@(Select-String -LiteralPath $file.FullName -Pattern '^\s*#print axioms\s+').Count
    if($count -ne $expected -or $count -eq 0){throw "公理声明行数不匹配 $m 实际 $count 预期 $expected"}
    $decls+=$count
    $complete[$m]=$true
    $rows.Add([pscustomobject]@{ Module=$m; Imports=($deps[$m] -join ' '); SHA256=$hashes[$m]; Exit=$code; AuditLines=$count; Log=$path })
  }
  if ($complete.Count -eq $before){throw ('循环或缺失依赖 '+(($map.Keys | Where-Object {-not $complete.ContainsKey($_)}) -join ' '))}
}
foreach($f in $files) {
  if($hashes[$f.BaseName] -ne (Get-FileHash -LiteralPath $f.FullName -Algorithm SHA256).Hash){ throw "构建期间更改了 $($f.Name)" }
}
if(@(Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.lean').Count -ne $files.Count){throw "文件集有变化"}
$rows | Export-Csv (Join-Path $audit 'manifest.csv') -Encoding utf8
"通过 $($complete.Count) 个模块，$decls 条 #print axioms 输出，退出码 0。时间 $((Get-Date).ToString('o'))" | Tee-Object -FilePath $report -Append

