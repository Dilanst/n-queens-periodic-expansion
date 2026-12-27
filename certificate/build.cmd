@echo off
call "C:\Program Files (x86)\Microsoft Visual Studio\18\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
cl /nologo /std:c++17 /O2 /fp:precise /EHsc /DDGR=%2 %1.cpp /Fe:%1%2.exe


