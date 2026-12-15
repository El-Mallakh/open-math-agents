@echo off
set "PATH=C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\sandbox\bin;%PATH%"
cd /d C:\fc\formal-conjectures
lake env lean "C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\sandbox\unsloth-tmp\probe_bisect_p6_t224.lean" > "C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\sandbox\unsloth-tmp\bisect_p6_t224.log" 2>&1
echo RC=%ERRORLEVEL% >> "C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\sandbox\unsloth-tmp\bisect_p6_t224.log"
echo fin> "C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\sandbox\unsloth-tmp\bisect_p6_t224.log.done"
