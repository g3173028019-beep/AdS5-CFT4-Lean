import AdS5CFT4.Protected.GravitonMellinMoment
/-! # The pole of the complete minimally coupled spin-two exchange
The quadratic residue and its associated regular polynomial come from the
same actual position-space metric and second stress vertex. No exchange
polynomial has been supplied as input. Mellin s,t here are the six-Gamma
(exponent) variables, so the single-trace stress pole is s=1. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real MeasureTheory Set Filter Contact Four Mellin Simplex
open scoped Topology
def stripped (s t:ℝ):=(8*π^2/3)*((t^2+(2-s-t)^2-t*(2-s-t))/(s-1)-s)
def spinResidue (t:ℝ):=(8*π^2/3)*(1-3*t+3*t^2)
theorem exchange_pole {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2):
    (∫ uv,extWeight s t uv*amplitude uv.1 uv.2 ∂pairs)=stripped s t*gamma6 s t:=by
  let B:=fun (g:Pattern) (uv:Pair)=>extWeight s t uv*g.cross uv/g.dbl
  have I (g:Pattern):Integrable (B g) pairs:=(Pattern.transform_L1 g hs ht h).div_const _
  have E (g:Pattern):(∫ uv,B g uv ∂pairs)=(g.coeff (weights s t hs ht h)/12*(gamma6 s t/(2*(s-1))))/g.dbl:=by
    unfold B;rw [integral_div,Pattern.moment_of_external_legs g hs ht h]
  have E0 (uv:Pair):extWeight s t uv*amplitude uv.1 uv.2= -256*π^2*five (B .ee uv) (B .eb uv) (B .be uv) (B .bb uv) (B .tr uv):=by
    unfold B amplitude five;ring
  simp_rw [E0];rw [integral_const_mul];unfold five
  have p:=integral_sub (I .ee) (I .eb)
  have q:=integral_sub ((I .ee).sub (I .eb)) (I .be)
  have r:=integral_add (((I .ee).sub (I .eb)).sub (I .be)) (I .bb)
  have u:=integral_add ((((I .ee).sub (I .eb)).sub (I .be)).add (I .bb)) (I .tr)
  simp only [Pi.add_apply,Pi.sub_apply] at p q r u;rw [u,r,q,p,E,E,E,E,E]
  simp only [weights,Pattern.dbl,Pattern.coeff,Pattern.left,Pattern.right,Edge.index,stripped]
  field_simp [show s-1≠0 by linarith] <;> ring
theorem pole_residue (t:ℝ):Tendsto (fun s=>(s-1)*stripped s t) (𝓝[>] 1) (𝓝 (spinResidue t)):=by
  let f:=fun s:ℝ=>(8*π^2/3)*(t^2+(2-s-t)^2-t*(2-s-t)-s*(s-1))
  have C:ContinuousAt f 1:=by unfold f;fun_prop
  have E:f 1=spinResidue t:=by unfold f spinResidue;ring
  rw [←E];apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s h;change 1<s at h;unfold f stripped;field_simp [(sub_pos.mpr h).ne'] <;> ring
theorem angular_positive (t:ℝ):0 < spinResidue t:=by
  unfold spinResidue;apply mul_pos (by positivity);nlinarith only [sq_nonneg (2*t-1)]
theorem pole_in_strip {t:ℝ} (ht:0<t) (h1:t<1):
    Tendsto (fun s=>(s-1)*((∫ uv,extWeight s t uv*amplitude uv.1 uv.2 ∂pairs)/gamma6 s t))
      (𝓝[>] 1) (𝓝 (spinResidue t)):=by
  apply (pole_residue t).congr'
  have R:∀ᶠ s in 𝓝[>] (1:ℝ),s<2-t:=mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin,R] with s hs H;change 1<s at hs;have K:0<2-s-t:=by linarith
  have G:gamma6 s t≠0:=by unfold gamma6;positivity [Gamma_pos_of_pos (show 0<s by linarith),Gamma_pos_of_pos ht,Gamma_pos_of_pos K]
  rw [exchange_pole hs ht (by linarith),mul_div_cancel_right₀ _ G]
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.exchange_pole
#print axioms AdS5CFT4.Protected.Witten.Graviton.pole_in_strip
