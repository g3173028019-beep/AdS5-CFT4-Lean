import AdS5CFT4.Perturbative.XXXTwoLoopChargePatch

/-! Transfer the complete local telescope identities to an arbitrary
finite periodic chain. An explicit restriction to a five-site
fiber intertwines every adjacent permutation and hence its sums
and products. The argument works for every global wave f and state. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open scoped BigOperators

theorem inter_add {L:ℕ}{R:Wave L→ₗ[ℂ] Wave5}{A B:Op L}{C D:Op5}
    (H:Intertwines R A C)(J:Intertwines R B D):Intertwines R (A+B) (C+D):=by
  intro f
  simp only [LinearMap.add_apply,map_add,H f,J f]
theorem inter_sub {L:ℕ}{R:Wave L→ₗ[ℂ] Wave5}{A B:Op L}{C D:Op5}
    (H:Intertwines R A C)(J:Intertwines R B D):Intertwines R (A-B) (C-D):=by
  intro f
  simp only [LinearMap.sub_apply,map_sub,H f,J f]
theorem inter_mul {L:ℕ}{R:Wave L→ₗ[ℂ] Wave5}{A B:Op L}{C D:Op5}
    (H:Intertwines R A C)(J:Intertwines R B D):Intertwines R (A*B) (C*D):=by
  intro f
  simp only [Module.End.mul_apply,H (B f),J f]
theorem inter_nat {L:ℕ}(R:Wave L→ₗ[ℂ] Wave5)(k:ℕ):
    Intertwines R (k:Op L) (k:Op5):=by
  intro f
  simp only [Module.End.natCast_apply,map_nsmul]

theorem inter_bracket {L:ℕ}{R:Wave L→ₗ[ℂ] Wave5}{A B:Op L}{C D:Op5}
    (H:Intertwines R A C)(J:Intertwines R B D):Intertwines R (bracket A B) (bracket C D):=
  inter_sub (inter_mul H J) (inter_mul J H)

theorem inter_localK1 {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L)(s:State L):
    Intertwines (restrictWave i s) (localK1 (fun j:ℕ=>globalP (i+(j:ZMod L)))) (localK1 localP):=by
  let R:=restrictWave i s
  have H0:Intertwines R (globalP (i+((0:ℕ):ZMod L))) (localP 0):=actual_intertwine_bond N i s 0
  have H1:Intertwines R (globalP (i+((1:ℕ):ZMod L))) (localP 1):=actual_intertwine_bond N i s 1
  have H2:Intertwines R (globalP (i+((2:ℕ):ZMod L))) (localP 2):=actual_intertwine_bond N i s 2
  have Q0:=inter_sub (inter_mul H1 H0) (inter_mul H0 H1)
  have Q1:=inter_sub (inter_mul H2 H1) (inter_mul H1 H2)
  exact inter_add (inter_add (inter_add (inter_bracket H2 Q0) (inter_bracket H1 Q0))
    (inter_bracket H0 Q0)) (inter_bracket H0 Q1)

theorem inter_localK2 {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L)(s:State L):
    Intertwines (restrictWave i s) (localK2 (fun j:ℕ=>globalP (i+(j:ZMod L)))) (localK2 localP):=by
  let R:=restrictWave i s
  have H0:Intertwines R (globalP (i+((0:ℕ):ZMod L))) (localP 0):=actual_intertwine_bond N i s 0
  have H1:Intertwines R (globalP (i+((1:ℕ):ZMod L))) (localP 1):=actual_intertwine_bond N i s 1
  have H2:Intertwines R (globalP (i+((2:ℕ):ZMod L))) (localP 2):=actual_intertwine_bond N i s 2
  have H3:Intertwines R (globalP (i+((3:ℕ):ZMod L))) (localP 3):=actual_intertwine_bond N i s 3
  have Hn:Intertwines R (2:Op L) (2:Op5):=inter_nat R 2
  have S0:=inter_add (inter_mul H0 H1) (inter_mul H1 H0)
  have S1:=inter_add (inter_mul H1 H2) (inter_mul H2 H1)
  have S2:=inter_add (inter_mul H2 H3) (inter_mul H3 H2)
  have Q0:=inter_sub (inter_mul H1 H0) (inter_mul H0 H1)
  have Q1:=inter_sub (inter_mul H2 H1) (inter_mul H1 H2)
  have Q2:=inter_sub (inter_mul H3 H2) (inter_mul H2 H3)
  have T0:=inter_sub (inter_mul (inter_mul H2 H1) H0) (inter_mul (inter_mul H0 H1) H2)
  have T1:=inter_sub (inter_mul (inter_mul H3 H2) H1) (inter_mul (inter_mul H1 H2) H3)
  have A:=inter_add (inter_add (inter_add (inter_add (inter_bracket S2 Q0) (inter_bracket S1 Q0))
    (inter_bracket S0 Q0)) (inter_bracket S0 Q1)) (inter_bracket S0 Q2)
  have B:=inter_add (inter_add (inter_add (inter_add (inter_bracket H3 T0) (inter_bracket H2 T0))
    (inter_bracket H1 T0)) (inter_bracket H0 T0)) (inter_bracket H0 T1)
  exact inter_add A (inter_mul Hn B)

theorem actual_lift_one {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L):
    localK1 (fun j:ℕ=>globalP (i+(j:ZMod L)))=2*(globalP i-globalP (i+1)):=by
  apply LinearMap.ext
  intro f
  funext s
  let R:=restrictWave i s
  have A:=inter_localK1 N i s f
  rw [actual_local_one] at A
  have H0:Intertwines R (globalP i) (localP 0):=by simpa using actual_intertwine_bond N i s 0
  have H1:Intertwines R (globalP (i+1)) (localP 1):=by simpa using actual_intertwine_bond N i s 1
  have B:=inter_mul (inter_nat R 2) (inter_sub H0 H1) f
  have E:=congrArg (fun g:Wave5=>g (pullState i s)) (A.trans B.symm)
  change _=_
  simpa [R,restrictWave,actual_fill_original N] using E

theorem actual_lift_two {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L):
    localK2 (fun j:ℕ=>globalP (i+(j:ZMod L)))=4*(globalP i-globalP (i+2)):=by
  apply LinearMap.ext
  intro f
  funext s
  let R:=restrictWave i s
  have A:=inter_localK2 N i s f
  rw [actual_local_two] at A
  have H0:Intertwines R (globalP i) (localP 0):=by simpa using actual_intertwine_bond N i s 0
  have H2:Intertwines R (globalP (i+2)) (localP 2):=by simpa using actual_intertwine_bond N i s 2
  have B:=inter_mul (inter_nat R 4) (inter_sub H0 H2) f
  have E:=congrArg (fun g:Wave5=>g (pullState i s)) (A.trans B.symm)
  simpa [R,restrictWave,actual_fill_original N] using E

#print axioms actual_lift_one
#print axioms actual_lift_two
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
