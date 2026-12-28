import AdS5CFT4.SUSY.RankWeakDisplacement
import AdS5CFT4.SUSY.RankGraphFlux
/-! Absolute selected displacement normalization at finite classical
rank and the narrow double-scale large-k match. Weak side convention
g= gYM²>0, lam=g N. Strong side original D5 flux q=πk/√lam.
Use the same actual translation source at both ends. All quantum
corrections to the selected collective sector remain outside. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankWeakDisplacement
open Real Filter
open scoped Topology
open AdS5CFT4.SUSY.RankNormal (c cpos)
theorem translation_source {z:ℝ}(Z:0<z):
 HasDerivAt (fun t:ℝ=>(z-t)⁻¹) (1/z^2) 0:=by
 have H:= (hasDerivAt_const (0:ℝ) z).fun_sub (hasDerivAt_id' (0:ℝ))
 have P:(z-0)≠0:=by simpa using Z.ne'
 have J:=H.inv P
 change HasDerivAt (fun t:ℝ=>(z-t)⁻¹) _ 0 at J
 simpa [div_eq_mul_inv] using J
def weakK(k:ℕ)(g:ℝ):ℝ:=2*color k/g
def leadK(N k lam:ℝ):ℝ:=N*k^3/(2*lam)
def strongK(N k lam:ℝ):ℝ:=
 N*sqrt lam/(2*π^3)*c (π*k/sqrt lam)^2/sqrt (c (π*k/sqrt lam))
theorem weak_ratio(k:ℕ){N lam:ℝ}(Kn:0<k)(Np:0<N)(Lp:0<lam):
 weakK k (lam/N)/leadK N k lam=1-((k:ℝ)⁻¹)^2:=by
 have K:(k:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt Kn)
 unfold weakK color leadK
 field_simp [K,Np.ne',Lp.ne'] <;>ring
lemma strong_shape {t:ℝ}(T:0<t):
 t^3*c (t⁻¹)^2/sqrt (c (t⁻¹))=(1+t^2)^2/sqrt (1+t^2):=by
 have H:c (t⁻¹)=(1+t^2)/t^2:=by unfold c;field_simp [T.ne'] <;>ring
 rw [H,Real.sqrt_div (by positivity),Real.sqrt_sq T.le]
 field_simp [T.ne',show sqrt (1+t^2)≠0 by positivity] <;>ring
theorem strong_ratio {N k lam:ℝ}(K:0<k)(Np:0<N)(Lp:0<lam):
 strongK N k lam/leadK N k lam=
 (1+(sqrt lam/(π*k))^2)^2/sqrt (1+(sqrt lam/(π*k))^2):=by
 let t:=sqrt lam/(π*k)
 have T:0<t:=by dsimp [t];positivity
 have H:t⁻¹=π*k/sqrt lam:=by dsimp [t];field_simp [Real.pi_ne_zero,K.ne',(sqrt_pos.mpr Lp).ne']
 have S:lam*sqrt lam/(π^3*k^3)=t^3:=by
  dsimp [t]
  rw [div_pow,mul_pow,show sqrt lam^3=lam*sqrt lam by
    rw [pow_succ,sq_sqrt Lp.le]]
 calc
  _=t^3*c (t⁻¹)^2/sqrt (c (t⁻¹)):=by
   rw [←S,H]
   unfold strongK leadK
   field_simp [Np.ne',Lp.ne',K.ne',pi_ne_zero,(sqrt_pos.mpr (cpos _)).ne'] <;>ring
  _=_:=strong_shape T
theorem weak_large_rank:
 Tendsto (fun k:ℕ=>1-((k:ℝ)⁻¹)^2) atTop (𝓝 1):=by
 have H:Tendsto (fun k:ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (H.pow 2)
theorem strong_double_scale {ι:Type*}{F:Filter ι}(t:ι→ℝ)
 (H:Tendsto t F (𝓝 0)):
 Tendsto (fun i=>(1+(t i)^2)^2/sqrt (1+(t i)^2)) F (𝓝 1):=by
 have C:ContinuousAt (fun x:ℝ=>(1+x^2)^2/sqrt (1+x^2)) 0:=by fun_prop (disch:=norm_num)
 simpa [Function.comp_def] using C.tendsto.comp H
#print axioms translation_source
#print axioms weak_ratio
#print axioms strong_ratio
#print axioms weak_large_rank
#print axioms strong_double_scale
end AdS5CFT4.SUSY.RankWeakDisplacement
