#!/bin/bash
# Writes and checks the record trees one after another, at low priority. Usage: queue.sh [threads, 2 unless given] [trees, all unless given]
# It can be stopped or killed at any moment. The same command goes on, and loses about a minute of work at most. What is finished is skipped.
cd "$(dirname "$0")" || exit 1; N=${1:-2}; M=${2:-99}; export PARTS=3000 TRY=1; mkdir -p results certificates
exec 9> certificates/queue.lock; flock -n 9 || { echo "a queue is running already"; exit 1; }
nice -n 15 cargo build --release --bin tree 2>&1 | grep -E '^error'; (cd check && nice -n 15 cargo build --release 2>&1 | grep -E '^error'); [ -x target/release/tree ] && [ -x check/target/release/tree-check ] || exit 1
one() { local n=$1 d=certificates/$1 t=results/tree-$1.txt  # name, goal, corners, seconds for one run
  [ $((M--)) -gt 0 ] || return
  if [ ! -f results/check-$n.txt ]; then
    [ $(df --output=avail -m . | tail -1) -lt 20000 ] && { echo "under 20 GB of disk, stopped"; exit 1; }
    nice -n 15 target/release/tree $d $2 $4 $N $(cat shapes/$3) >> $t 2>&1; echo "$n: $(tail -1 $t)"; tail -1 $t | grep -q Complete || return
    nice -n 15 check/target/release/tree-check $d $N > results/new-$n.txt 2>&1 && mv results/new-$n.txt results/check-$n.txt || { echo "$n: REFUSED, see results/new-$n.txt"; return; }; fi
  if [ ! -f results/second-$n.txt ]; then
    nice -n 15 python3 -I check/second.py $d 1 $N > results/new-second-$n.txt 2>&1 && mv results/new-second-$n.txt results/second-$n.txt || { echo "$n: not accepted by second.py, see results/new-second-$n.txt"; return; }; fi
  echo "$n: accepted by both checkers"; }
# each minute: load of the machine, free memory, and the processor (in % of one thread) and memory of this queue
me=$$; ( while sleep ${n:-5} 9>&- && kill -0 $me 2>/dev/null; do echo "$(date '+%F %T') load $(cut -d' ' -f1 /proc/loadavg) free $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) MB, queue $(ps -eo pgid=,pcpu=,rss= | awk -v g="$(ps -o pgid= -p $me)" '$1==g+0{c+=$2;m+=$3} END{printf "%d%% %d MB", c, m/1024}')"; n=60; done >> results/load.txt ) 9>&- &
one five-flip-9950 9950 s5.args 9000
NOFLIP=1 one five-noflip-9930 9930 s5-noflip.args 9000
NOFLIP=1 one five-noflip-9950 9950 s5-noflip.args 43200
