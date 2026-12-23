"""A hand-sized single public 3-CNF realizing both modes. The candidate
set {0000,1001} substitutes for the general Cook--Levin source. Every
internal slot is tested directly; neither h nor a supplied truth table is
used to accept a witness. Counts are of occupied tags, not assignments.
"""
from itertools import product
from pathlib import Path
import json
from examples import total
from pinned_examples import encode, evaluate, candidates
from cut_examples import build
from mixed_examples import recover

OUT=Path(__file__).parent/"examples"
BITS=(0,1)


def text(w):
    return "".join(map(str,w))


def forbid(i):
    return ((0,i),(0,i))


def conjunction(u,x,y):
    return [((0,u),(1,x)),((0,u),(1,y)),((1,u),(0,x),(0,y))]


def source():
    # Original indices d,pad,s,t,a[4],b[4],u,v.
    # pad=0. b1=b2=0, b0=b3.  a<=b.  v=d&s&t enforces strictness.
    phi=[forbid(1),forbid(9),forbid(10),
         ((0,8),(1,11)),((1,8),(0,11))]
    phi += [((0,i),(1,8)) for i in range(4,8)]
    phi += [((0,4),(0,5)),((0,4),(0,6))]
    phi += conjunction(12,0,2)+conjunction(13,12,3)
    phi += [((0,13),(1,8)),((0,13),(0,4),(0,7))]
    return phi


def emit(F,base):
    raw=encode(F)
    assert recover(raw)==F
    m=1+max(i for c in F for _,i in c)
    rows=["c both internal representations, one positive problem",
          "c prefix order mode, zero, side, tag, four address bits; then four candidate bits",
          f"p cnf {m} {len(F)}"]
    for c in F:
        rows.append(" ".join(str(i+1 if s else -(i+1)) for s,i in c)+" 0")
    base.with_suffix(".cnf").write_text("\n".join(rows)+"\n",encoding="ascii")
    base.with_suffix(".bits").write_text(raw,encoding="ascii")
    base.with_suffix(".query").write_text("".join(b+b for b in raw)+"01"+"1"*8,encoding="ascii")
    reloaded=[]
    for row in base.with_suffix(".cnf").read_text("ascii").splitlines()[3:]:
        lits=list(map(int,row.split()))
        assert len(lits)==4 and lits[-1]==0
        reloaded.append(tuple((int(v>0),abs(v)-1) for v in lits[:3]))
    assert reloaded==F and encode(reloaded)==base.with_suffix(".bits").read_text("ascii")
    query=base.with_suffix(".query").read_text("ascii")
    assert query[:-10:2]==query[1:-10:2]==raw and query[-10:]=="01"+"1"*8


def witnesses(F,pref):
    # The last clause is a tautology. Its fresh index, if used nowhere
    # else, can be set to zero. Omitted trailing bits default to false.
    free=sorted({i for c in F[:-1] for _,i in c if i>=len(pref)})
    assert set(range(16,20))<=set(free)
    confirms={}
    for values in product(BITS, repeat=len(free)):
        alpha=dict(enumerate(pref))
        alpha.update(zip(free,values))
        if not evaluate(F,alpha):continue
        b=text([alpha[i] for i in range(16,20)])
        if b not in confirms:
            w=text([alpha.get(i,0) for i in range(max(alpha)+1)])
            assert evaluate(F,dict(enumerate(map(int,w))))
            assert w.startswith(text(pref)) and w[16:20]==b
            confirms[b]=w
    return confirms


def check_board():
    phi=source()
    F,length,radius=build(phi,8)
    base=OUT/"positive-both"
    emit(F,base)
    table={}
    packets={}
    done=0
    totals=[[0,0],[0,0]]
    for a in product(BITS,repeat=4):
        key=text(a)
        row={}
        for d in BITS:
            codes,per_side=[],[]
            for s in BITS:
                answers=set()
                for t in BITS:
                    port=(d,0,s,t)+a
                    cand=[p+port for p in candidates(False)]
                    assert evaluate(F,dict(enumerate(cand[0])))
                    # Every other corner violates one of the three unit clauses.
                    assert all(not evaluate(F[:3],dict(enumerate(p))) for p in cand[2:])
                    found=witnesses(F,cand[1])
                    assert all(len(w)<=length+1 for w in found.values())
                    expect={w for w in ("0000","1001") if w>=key and (not (d&s&t) or w>key)}
                    assert set(found)==expect
                    answers.update(found)
                    flags=[1,int(bool(found))]+[0]*6
                    matrix=[sum(flags[i^j]<<j for j in range(8)) for i in range(8)]
                    value=total(matrix)
                    assert value==int(not found)
                    codes.append(value)
                    totals[d][s]+=int(bool(found))
                    if key=="1001":
                        packets[f"{d}{s}{t}"]={"port":text(port),"candidates":sorted(found),
                             "K15":value,"SAT_witness":found.get("1001")}
                    done+=1
                per_side.append(sorted(answers))
            assert per_side[0]==per_side[1]
            row[str(d)]={"witness_projection":per_side,"K15":text(codes),
                         "parity":sum(codes)%2}
        assert row["0"]["witness_projection"]==row["1"]["witness_projection"]
        assert row["0"]["parity"]==0 and row["1"]["parity"]==int(key=="1001")
        table[key]=row
    assert totals==[[20,20],[20,19]]
    assert table["1001"]["1"]["K15"]=="0001" and table["1001"]["0"]["K15"]=="0000"
    assert len({p["SAT_witness"] for p in packets.values() if p["SAT_witness"]})==7
    summary={"clauses":len(F),"formula_bits":length,"wire_radius":radius,
             "checked_ports":done,"candidate_set":["0000","1001"],"peak":"1001",
             "tag_counts_by_mode":totals,"peak_K15_by_mode":["0000","0001"],
             "packet_at_peak":"1001"+" / "+"00 01 10","full_witnesses_at_peak":7,
             "peak_without_witness":"mode 1, side 1, internal tag 1 only"}
    result=dict(summary,table=table,peak_records=packets)
    base.with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    return summary


def families():
    counts={"families":0,"addresses":0,"valid_packets":0,"exhaustive_packets":0,
            "self_valid_but_not_exhaustive":0,"unmatched_positive_slots":0}
    for mask in range(1,256,2):
        C=[a for a in range(8) if mask&(1<<a)]
        h=max(C)
        counts["families"]+=1
        left,right=set(),set()
        for a in range(8):
            counts["addresses"]+=1
            all_tags=set()
            for b in C:
                if a>b:continue
                tags={(0,0),(0,1),(1,0)}
                if b>a:tags.add((1,1))
                all_tags.update(tags)
                counts["valid_packets"]+=1
                assert ((0,1) in tags) and ((1,1) in tags)==(b>a)
            for b in C:
                if a>b:continue
                complete=(b>a or a==h)
                counts["exhaustive_packets"]+=int(complete)
                counts["self_valid_but_not_exhaustive"]+=int(b==a and not complete)
                assert complete==((3+(b>a))==len(all_tags))
            for s,t in all_tags:(left if s==0 else right).add((a,t))
        assert left-right=={(h,1)} and not right-left
        assert (h,0) in right and len(left)==2*(h+1) and len(right)==2*h+1
        counts["unmatched_positive_slots"]+=len(left-right)
    return counts


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(board=check_board(),symbolic=families()),indent=2))
