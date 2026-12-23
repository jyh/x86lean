#!/bin/bash
# every build step of the referee job, four at a time, static programs; a step that fails is run once more alone and then named
mkdir -p "$RUNNER_TEMP/bin"; printf '#!/bin/bash\nexec /usr/bin/gcc -static "$@"\n' > "$RUNNER_TEMP/bin/gcc"; chmod +x "$RUNNER_TEMP/bin/gcc"; export PATH="$RUNNER_TEMP/bin:$PATH"
cd hwprobe; one() { s=$(date +%s); timeout 420 bash ../lab/steps/$1.sh > /tmp/$1.out 2>&1; r=$?; echo "$1 rc $r $(( $(date +%s) - s )) s"; [ $r = 0 ] || echo $1 >> /tmp/again; }; export -f one
one 000; ls ../lab/steps | sed 's/\.sh//' | grep -v '^000$' | xargs -P 4 -I{} bash -c 'one {}' | sort -k4,4nr | head -90
if [ -s /tmp/again ]; then mv /tmp/again /tmp/first; for n in $(cat /tmp/first); do one $n; done; fi
[ -s /tmp/again ] && for n in $(cat /tmp/again); do echo "FAILED $n: $(tail -3 /tmp/$n.out | tr '\n' ' ' | cut -c1-300)"; done
mkdir -p ../programs; for f in *probe *probe_plant; do [ -x "$f" ] && file "$f" | grep -q 'statically linked' && cp "$f" ../programs/; done; ls ../programs | grep -c 'probe$'; ls ../programs | grep -c 'plant$'
