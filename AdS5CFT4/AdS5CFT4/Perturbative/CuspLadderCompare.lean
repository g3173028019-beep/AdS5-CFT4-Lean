import AdS5CFT4.Perturbative.CuspLadderMajorant

/-! Positive Volterra comparison of the actual finite
ordered ladder sums with a continuous sub/supersolution.
The upper comparison has a true vanishing remainder
D*L_n, controlled by the double factorial majorant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open MeasureTheory Set intervalIntegral Filter
open scoped Topology BigOperators

theorem step_zero(P:ℝ×ℝ→ℝ)(z:ℝ×ℝ):step P (fun _=>0) z=0:=by simp [step]

theorem step_add {P F G:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous F)(C:Continuous G)(T S:ℝ):
    step P (F+G) (T,S)=step P F (T,S)+step P G (T,S):=by
  unfold step
  have E:∀u:ℝ, (∫v in (0:ℝ)..S,P (u,v)*(F+G) (u,v))=
      (∫v in (0:ℝ)..S,P (u,v)*F (u,v))+(∫v in (0:ℝ)..S,P (u,v)*G (u,v)):=by
    intro u
    simp only [Pi.add_apply,mul_add]
    have H1:Continuous (fun v:ℝ=>P (u,v)*F (u,v)):=
      (A.mul B).comp (continuous_const.prodMk continuous_id)
    have H2:Continuous (fun v:ℝ=>P (u,v)*G (u,v)):=
      (A.mul C).comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add (H1.intervalIntegrable 0 S) (H2.intervalIntegrable 0 S)
  simp_rw [E]
  have I:Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)*F (u,v)):=by
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact A.mul B
  have J:Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)*G (u,v)):=by
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact A.mul C
  exact intervalIntegral.integral_add (I.intervalIntegrable _ _) (J.intervalIntegrable _ _)

theorem step_scale(P F:ℝ×ℝ→ℝ)(d T S:ℝ):
    step P (d • F) (T,S)=d*step P F (T,S):=by
  unfold step
  simp only [Pi.smul_apply,smul_eq_mul,show ∀u v:ℝ,P (u,v)*(d*F (u,v))=d*(P (u,v)*F (u,v)) by intros;ring,
    intervalIntegral.integral_const_mul]

theorem step_mono {P F G:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous F)(C:Continuous G)
    (P0:∀z,0≤P z)(T S:ℝ)(t:0≤T)(s:0≤S)
    (L:∀u∈Icc 0 T,∀v∈Icc 0 S,F (u,v)≤G (u,v)):
    step P F (T,S)≤ step P G (T,S):=by
  unfold step
  have I:Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)*F (u,v)):=by
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact A.mul B
  have J:Continuous (fun u:ℝ=>∫v in (0:ℝ)..S,P (u,v)*G (u,v)):=by
    apply continuous_parametric_intervalIntegral_of_continuous'
    exact A.mul C
  apply intervalIntegral.integral_mono_on t (I.intervalIntegrable _ _) (J.intervalIntegrable _ _)
  intro u U
  apply intervalIntegral.integral_mono_on s
  · exact ((A.mul B).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact ((A.mul C).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · intro v V;exact mul_le_mul_of_nonneg_left (L u U v V) (P0 _)

def packet(P:ℝ×ℝ→ℝ):ℕ→ℝ×ℝ→ℝ
  | 0=>fun _=>0
  | n+1=>fun z=>1+step P (packet P n) z

theorem packet_cont {P:ℝ×ℝ→ℝ}(A:Continuous P)(n:ℕ):Continuous (packet P n):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>exact continuous_const.add (step_cont A ih)

theorem packet_increment {P:ℝ×ℝ→ℝ}(A:Continuous P)(n:ℕ):
    packet P (n+1)=packet P n+ladder P n:=by
  induction n with
  | zero=>funext z; simp [packet,ladder,step_zero]
  | succ n ih=>
    funext z
    obtain ⟨T,S⟩:=z
    change 1+step P (packet P (n+1)) (T,S)=1+step P (packet P n) (T,S)+step P (ladder P n) (T,S)
    rw [ih,step_add A (packet_cont A n) (ladder_cont A n)]
    ring

theorem packet_sum {P:ℝ×ℝ→ℝ}(A:Continuous P)(n:ℕ)(z:ℝ×ℝ):
    packet P n z=∑j∈Finset.range n,ladder P j z:=by
  induction n with
  | zero=>simp [packet]
  | succ n ih=>rw [packet_increment A,Pi.add_apply,ih,Finset.sum_range_succ]

theorem positive_compare {P G:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous G)
    {M C D T S:ℝ}(m:0≤M)(P0:∀z,0≤P z ∧ P z≤M)
    (t:0≤T)(s:0≤S)
    (L:∀u∈Icc 0 T,∀v∈Icc 0 S,0≤G (u,v) ∧ G (u,v)≤D ∧
      1+step P G (u,v)≤G (u,v) ∧ G (u,v)≤C+step P G (u,v)):
    (∑'n,ladder P n (T,S))≤G (T,S) ∧ G (T,S)≤C*(∑'n,ladder P n (T,S)):=by
  have E:∀n,∀u∈Icc 0 T,∀v∈Icc 0 S,
      packet P n (u,v)≤G (u,v) ∧
      G (u,v)≤C*packet P n (u,v)+D*ladder P n (u,v):=by
    intro n
    induction n with
    | zero=>
      intro u U v V
      simp only [packet,ladder,mul_zero,zero_add,mul_one]
      exact ⟨(L u U v V).1,(L u U v V).2.1⟩
    | succ n ih=>
      intro u U v V
      have F1:step P (packet P n) (u,v)≤ step P G (u,v):=
        step_mono A (packet_cont A n) B (fun z=>(P0 z).1) u v U.1 V.1
          (fun x X y Y=>(ih x ⟨X.1,X.2.trans U.2⟩ y ⟨Y.1,Y.2.trans V.2⟩).1)
      have C2:Continuous ((C • packet P n)+(D • ladder P n)):=
        ((packet_cont A n).const_smul C).add ((ladder_cont A n).const_smul D)
      have F2:step P G (u,v)≤ step P ((C • packet P n)+(D • ladder P n)) (u,v):=
        step_mono A B C2 (fun z=>(P0 z).1) u v U.1 V.1
          (fun x X y Y=>(ih x ⟨X.1,X.2.trans U.2⟩ y ⟨Y.1,Y.2.trans V.2⟩).2)
      rw [packet,ladder]
      constructor
      · linarith [(L u U v V).2.2.1]
      · rw [step_add A ((packet_cont A n).const_smul C) ((ladder_cont A n).const_smul D),
          step_scale,step_scale] at F2
        linarith [(L u U v V).2.2.2]
  have J:=packet_summable A m P0 T S t s
  have S1:Tendsto (fun n=>packet P n (T,S)) atTop (𝓝 (∑'n,ladder P n (T,S))):=by
    simp_rw [packet_sum A]
    exact J.hasSum.tendsto_sum_nat
  have S2:Tendsto (fun n=>C*packet P n (T,S)+D*ladder P n (T,S)) atTop
      (𝓝 (C*(∑'n,ladder P n (T,S)))):=by
    simpa using (S1.const_mul C).add (J.tendsto_atTop_zero.const_mul D)
  constructor
  · exact le_of_tendsto S1 (Eventually.of_forall (fun n=>(E n T ⟨t,le_rfl⟩ S ⟨s,le_rfl⟩).1))
  · exact ge_of_tendsto S2 (Eventually.of_forall (fun n=>(E n T ⟨t,le_rfl⟩ S ⟨s,le_rfl⟩).2))

#print axioms positive_compare
end AdS5CFT4.Perturbative.CuspLadder
