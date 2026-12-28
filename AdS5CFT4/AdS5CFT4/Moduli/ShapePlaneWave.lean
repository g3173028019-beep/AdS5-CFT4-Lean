import AdS5CFT4.Moduli.ShapePlanePolar
import AdS5CFT4.Moduli.ShapePlaneAngular
/-! Arbitrary nonradial planar Fourier sources. The local angular jet
is integrated rather than stipulated. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Set Filter MeasureTheory
open scoped Topology
def wave(a b:ℝ)(p:ℝ×ℝ):ℝ:=cos (a*p.1+b*p.2)
private def poly(a b r θ:ℝ):ℝ:=1-(r^2/2)*proj2 a b θ^2+(r^4/24)*proj2 a b θ^4
theorem wave_angular_jet(a b:ℝ):
    ∃C:ℝ,∀r∈Ioc (0:ℝ) 1,|meanCircle (wave a b) r-1-(-(a^2+b^2)/4)*r^2-((a^2+b^2)^2/64)*r^4|≤C*r^5:=by
  let A:=Ioo (-π) π
  let norm:=1/(2*π)
  let C:ℝ:=(|a|+|b|)^6/720
  have cp:Continuous (proj2 a b):=by unfold proj2;fun_prop
  have ang2:IntegrableOn (fun θ=>proj2 a b θ^2) A:=((cp.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ang4:IntegrableOn (fun θ=>proj2 a b θ^4) A:=((cp.pow 4).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have Ione:IntegrableOn (fun _:ℝ=>(1:ℝ)) A:=integrableOn_const (by simp [A])
  refine ⟨C,fun r hr=>?_⟩
  have rp:=hr.1
  have fco:Continuous (fun θ=>wave a b (ray r θ)):=by unfold wave ray;fun_prop
  have pco:Continuous (poly a b r):=by unfold poly;fun_prop
  have fi:IntegrableOn (fun θ=>wave a b (ray r θ)) A:=(fco.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have pi':IntegrableOn (poly a b r) A:=(pco.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have B(θ:ℝ):|wave a b (ray r θ)-poly a b r θ|≤C*r^5:=by
    have id:wave a b (ray r θ)=cos (r*proj2 a b θ):=by unfold wave ray proj2;congr 1;ring
    have ip:poly a b r θ=1-(r*proj2 a b θ)^2/2+(r*proj2 a b θ)^4/24:=by unfold poly;ring
    rw [id,ip]
    apply (global_cos_jet _).trans
    have bound:=pow_le_pow_left₀ (abs_nonneg _) (bounded_projection a b θ) 6
    rw [show |proj2 a b θ|^6=proj2 a b θ^6 from Even.pow_abs (by decide : Even 6) _] at bound
    have rk:r^6≤r^5:=by convert mul_le_mul_of_nonneg_left hr.2 (pow_nonneg rp.le 5) using 1 <;>ring
    dsimp [C]
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg rp.le 6),mul_le_mul_of_nonneg_right rk (pow_nonneg (show 0≤|a|+|b| by positivity) 6)]
  have cmp:=norm_integral_le_of_norm_le (f:=fun θ=>wave a b (ray r θ)-poly a b r θ) (show IntegrableOn (fun _:ℝ=>C*r^5) A from integrableOn_const (by simp [A]))
    (Eventually.of_forall (fun θ=>by simpa only [Real.norm_eq_abs] using B θ))
  have vol:(∫_ in A,C*r^5)=C*r^5*(2*π):=by
    conv_lhs=>congr;rfl;intro θ;rw [←mul_one (C*r^5)]
    rw [integral_const_mul,measure_angle]
  have ans:=angular_pair a b
  have j:IntegrableOn (fun θ=>1-r^2/2*proj2 a b θ^2) A:=Ione.sub (ang2.const_mul _)
  have ex:norm*(∫θ in A,poly a b r θ)=1-(a^2+b^2)/4*r^2+(a^2+b^2)^2/64*r^4:=by
    unfold poly;rw [integral_add j (ang4.const_mul _),integral_sub Ione (ang2.const_mul _),measure_angle,integral_const_mul,integral_const_mul,ans.1,ans.2]
    dsimp [norm];field_simp [pi_ne_zero] <;>ring
  rw [Real.norm_eq_abs,integral_sub fi pi',vol] at cmp
  have npos:0≤norm:=by dsimp [norm];positivity
  have k:=mul_le_mul_of_nonneg_left cmp npos
  rw [←abs_of_nonneg npos,←abs_mul] at k
  have lhs: norm*((∫θ in A,wave a b (ray r θ))-(∫θ in A,poly a b r θ))=meanCircle (wave a b) r-1-(-(a^2+b^2)/4)*r^2-((a^2+b^2)^2/64)*r^4:=by
    rw [mul_sub,ex];change norm*_-(1-(_)+_)=norm*_-1-_-_;ring
  rw [lhs,abs_of_nonneg npos] at k
  convert k using 1 <;> dsimp [norm] <;>field_simp [pi_ne_zero] <;>ring
#print axioms wave_angular_jet
end AdS5CFT4.Moduli.Shape
