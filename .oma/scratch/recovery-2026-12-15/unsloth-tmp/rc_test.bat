@echo off
cmd /c "exit 3"
echo RC=%ERRORLEVEL%>> rc_test1.txt
echo RC=%ERRORLEVEL% >> rc_test2.txt
