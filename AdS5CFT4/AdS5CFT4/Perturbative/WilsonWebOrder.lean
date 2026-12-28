import AdS5CFT4.Perturbative.CuspLadderCompare

/-! Two-exchange ordered Wilson words. The physical rung
can be the actual cusp propagator (with finite regulators),
or any continuous pair kernel. Measure the actual crossed
time order, the complementary two nested order domains,
and the subtraction in log W. No complete two-loop gauge
cusp calculation is inferred from this free-exchange web. -/
noncomputable section
namespace AdS5CFT4.Perturbative.WilsonWeb
open MeasureTheory Set intervalIntegral AdS5CFT4.Perturbative.CuspLadder

def oneRung(P:ℝ×ℝ→ℝ)(z:ℝ×ℝ):ℝ:=step P (fun _=>1) z

theorem oneRung_cont {P:ℝ×ℝ→ℝ}(A:Continuous P):Continuous (oneRung P):=by
  unfold oneRung
  exact step_cont (F:=fun _:ℝ×ℝ=>1) A continuous_const

theorem oneRung_loc(P:ℝ×ℝ→ℝ)(T S:ℝ):
    oneRung P (T,S)=∫t in (0:ℝ)..T,∫s in (0:ℝ)..S,P (t,s):=by simp [oneRung,step]

def direct(P:ℝ×ℝ→ℝ)(T S:ℝ):ℝ:=step P (oneRung P) (T,S)
def cross(P:ℝ×ℝ→ℝ)(T S:ℝ):ℝ:=
  ∫t in (0:ℝ)..T,∫s in (0:ℝ)..S,P (t,s)*(∫u in (0:ℝ)..t,∫v in s..S,P (u,v))

theorem actual_cross_tail {P:ℝ×ℝ→ℝ}(A:Continuous P)(T s S:ℝ):
    (∫u in (0:ℝ)..T,∫v in s..S,P (u,v))=oneRung P (T,S)-oneRung P (T,s):=by
  rw [oneRung_loc,oneRung_loc]
  have C (u:ℝ):Continuous (fun v:ℝ=>P (u,v)):=A.comp (continuous_const.prodMk continuous_id)
  have E (u:ℝ):(∫v in s..S,P (u,v))=(∫v in (0:ℝ)..S,P (u,v))-(∫v in (0:ℝ)..s,P (u,v)):=by
    have J:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((C u).intervalIntegrable 0 s) ((C u).intervalIntegrable s S)
    linarith
  simp_rw [E]
  have D (a:ℝ):Continuous (fun u:ℝ=>∫v in (0:ℝ)..a,P (u,v)):=by
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact A
  rw [intervalIntegral.integral_sub ((D S).intervalIntegrable _ _) ((D s).intervalIntegrable _ _)]

theorem cross_is_ordered {P:ℝ×ℝ→ℝ}(A:Continuous P)(T S:ℝ):
    cross P T S=step P (fun z=>oneRung P (z.1,S)-oneRung P z) (T,S):=by
  unfold cross step
  simp_rw [actual_cross_tail A]

theorem pair_domains {P:ℝ×ℝ→ℝ}(A:Continuous P)(T S:ℝ):
    direct P T S+cross P T S=step P (fun z=>oneRung P (z.1,S)) (T,S):=by
  rw [cross_is_ordered A]
  unfold direct
  have C:Continuous (oneRung P):=oneRung_cont A
  have B:Continuous (fun z:ℝ×ℝ=>oneRung P (z.1,S)):=by
    have D : Continuous (fun z:ℝ×ℝ=>(z.1,S)):=continuous_fst.prodMk continuous_const
    change Continuous ((oneRung P) ∘ (fun z:ℝ×ℝ=>(z.1,S)))
    exact C.comp D
  let W:ℝ×ℝ→ℝ:=fun z=>oneRung P (z.1,S)
  let D:ℝ×ℝ→ℝ:=fun z=>oneRung P (z.1,S)-oneRung P z
  have DC:Continuous D:=B.sub C
  have J:=step_add A C DC T S
  have E:oneRung P+D=W:=by funext z;simp only [Pi.add_apply,D,W];ring
  rw [E] at J
  exact J.symm

/-- The two actual order domains partition the square
of the integrated one-rung coefficient, including the
factor of two from the two orders on the first ray. -/
theorem literal_order_identity {P:ℝ×ℝ→ℝ}(A:Continuous P)(T S:ℝ):
    direct P T S+cross P T S=(oneRung P (T,S))^2/2:=by
  rw [pair_domains A]
  unfold step
  simp_rw [intervalIntegral.integral_mul_const]
  have J (t:ℝ):HasDerivAt (fun u=>oneRung P (u,S))
      (∫v in (0:ℝ)..S,P (t,v)) t:=by
    unfold oneRung
    simpa only [mul_one] using rung_first_jet (F:=fun _:ℝ×ℝ=>1) A continuous_const t S
  have K (t:ℝ):HasDerivAt (fun u=>(oneRung P (u,S))^2/2)
      ((∫v in (0:ℝ)..S,P (t,v))*oneRung P (t,S)) t:=by
    convert ((J t).pow 2).div_const 2 using 1 <;> (try simp only [Pi.pow_apply]) <;>ring
  have M:Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)):=by
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact A
  have C:Continuous (fun t:ℝ=>(∫v in (0:ℝ)..S,P (t,v))*oneRung P (t,S)):=
    M.mul ((oneRung_cont A).comp (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>K x) (C.intervalIntegrable _ _),oneRung_loc P 0 S]
  simp

#print axioms actual_cross_tail
#print axioms literal_order_identity
end AdS5CFT4.Perturbative.WilsonWeb
