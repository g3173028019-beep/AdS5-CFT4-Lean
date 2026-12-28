import AdS5CFT4.Protected.HKLLBesselRecurrence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-! Selected normalizable HKLL reconstruction: an analytic boundary
plane wave extends to imaginary spatial arguments, whose genuine
compact-ball integral solves the real Poincare radial KG equation.
This does not assert operator locality, arbitrary test distributions,
or interaction-free reconstruction beyond the selected linear problem. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex Set Filter
open scoped Topology

def plane(ω p₁ p₂ p₃:ℝ):V4:=![-Complex.I*ω,-(p₁:ℂ),-(p₂:ℂ),-(p₃:ℂ)]
def qSquare(ω p₁ p₂ p₃:ℝ):ℝ:=ω^2-p₁^2-p₂^2-p₃^2
lemma plane_B(ω p₁ p₂ p₃:ℝ):
    bilinear (plane ω p₁ p₂ p₃) (plane ω p₁ p₂ p₃)=-(qSquare ω p₁ p₂ p₃:ℂ):=by
  simp [bilinear,plane,qSquare,Fin.sum_univ_succ]
  ring_nf;simp only [Complex.I_sq];ring
def normalizer(d:ℝ):ℂ:=(Real.Gamma (d-1):ℂ)/((π:ℂ)^2*(Real.Gamma (d-3):ℂ))
def smear(d:ℝ)(v:V4)(z:ℝ):ℂ:=normalizer d*(z^d:ℝ)*waveDef d v 0 z
def smearPrime(d:ℝ)(v:V4)(z:ℝ):ℂ:=normalizer d*
  ((d*(z^(d-1)):ℝ)*waveDef d v 0 z+(z^d:ℝ)*waveDef d v 1 z)
def smearSecond(d:ℝ)(v:V4)(z:ℝ):ℂ:=normalizer d*
  ((d*(d-1)*z^(d-2):ℝ)*waveDef d v 0 z+
   (2*d*z^(d-1):ℝ)*waveDef d v 1 z+(z^d:ℝ)*waveDef d v 2 z)
lemma pow_jet(d z:ℝ)(hz:0<z):HasDerivAt (fun z:ℝ=>((z^d:ℝ):ℂ)) ((d*z^(d-1):ℝ):ℂ) z:=
  (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).ofReal_comp
lemma smear_jet(d:ℝ)(hd:3<d)(v:V4)(z:ℝ)(hz:0<z):
    HasDerivAt (smear d v) (smearPrime d v z) z:=by
  have H:=((pow_jet d z hz).mul (actual_wave_deriv d hd v 0 (z:ℂ)).comp_ofReal).const_mul (normalizer d)
  convert H using 1
  · ext y;unfold smear;simp only [Pi.mul_apply];ring
  · unfold smearPrime;push_cast;ring
lemma smear_second_jet(d:ℝ)(hd:3<d)(v:V4)(z:ℝ)(hz:0<z):
    HasDerivAt (smearPrime d v) (smearSecond d v z) z:=by
  have A:=(((pow_jet (d-1) z hz).const_mul (d:ℂ)).mul (actual_wave_deriv d hd v 0 (z:ℂ)).comp_ofReal)
  have B:=((pow_jet d z hz).mul (actual_wave_deriv d hd v 1 (z:ℂ)).comp_ofReal)
  have H:=(A.add B).const_mul (normalizer d)
  convert H using 1
  · ext y;simp [smearPrime]
  · unfold smearSecond
    push_cast
    rw [show d-1-1=d-2 by ring]
    ring
lemma actual_second(d:ℝ)(hd:3<d)(v:V4)(z:ℝ)(hz:0<z):
    deriv (deriv (smear d v)) z=smearSecond d v z:=by
  have E:deriv (smear d v)=ᶠ[𝓝 z] smearPrime d v:=by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact (smear_jet d hd v y hy).deriv
  rw [Filter.EventuallyEq.deriv_eq E]
  exact (smear_second_jet d hd v z hz).deriv
theorem actual_radial_KG(d:ℝ)(hd:3<d)(ω p₁ p₂ p₃:ℝ)(z:ℝ)(hz:0<z):
    let v:=plane ω p₁ p₂ p₃
    (z:ℂ)^2*deriv (deriv (smear d v)) z-3*(z:ℂ)*deriv (smear d v) z+
      ((qSquare ω p₁ p₂ p₃:ℂ)*(z:ℂ)^2-(d:ℂ)*((d:ℂ)-4))*smear d v z=0:=by
  dsimp only
  let v:=plane ω p₁ p₂ p₃
  change (z:ℂ)^2*deriv (deriv (smear d v)) z-3*(z:ℂ)*deriv (smear d v) z+
      ((qSquare ω p₁ p₂ p₃:ℂ)*(z:ℂ)^2-(d:ℂ)*((d:ℂ)-4))*smear d v z=0
  rw [actual_second d hd v z hz,(smear_jet d hd v z hz).deriv]
  have H:=actual_bessel_ODE d hd v (z:ℂ)
  rw [show bilinear v v=-(qSquare ω p₁ p₂ p₃:ℂ) from plane_B ..] at H
  have X:(z:ℂ)*(z^(d-1):ℝ)=(z^d:ℝ):=by
    exact_mod_cast (show z*z^(d-1)=z^d by
      calc _=z^(1:ℝ)*z^(d-1):=by simp
           _=_:=by rw [←Real.rpow_add hz];congr 1;ring)
  have Y:(z:ℂ)*(z^(d-2):ℝ)=(z^(d-1):ℝ):=by
    exact_mod_cast (show z*z^(d-2)=z^(d-1) by
      calc _=z^(1:ℝ)*z^(d-2):=by simp
           _=_:=by rw [←Real.rpow_add hz];congr 1;ring)
  unfold smear smearPrime smearSecond
  push_cast
  calc
    _=normalizer d*(z:ℂ)*(z^d:ℝ)*
      ((z:ℂ)*waveDef d v 2 z+(2*(d:ℂ)-3)*waveDef d v 1 z+
        (z:ℂ)*(qSquare ω p₁ p₂ p₃:ℂ)*waveDef d v 0 z):=by
      linear_combination (normalizer d)*(d:ℂ)*((d:ℂ)-1)*(z:ℂ)*waveDef d v 0 z*Y+
        (normalizer d)*((d:ℂ)*((d:ℂ)-1)-3*(d:ℂ))*waveDef d v 0 z*X+
        (normalizer d)*(2*(d:ℂ))*(z:ℂ)*waveDef d v 1 z*X
    _=0:=by rw [H];ring
theorem actual_normalizable_boundary(d:ℝ)(hd:3<d)(v:V4):
    Tendsto (fun z:ℝ=>smear d v z/(z^d:ℝ)) (𝓝[>] 0) (𝓝 1):=by
  have H:ContinuousAt (fun z:ℝ=>normalizer d*waveDef d v 0 (z:ℂ)) 0:=
    ((actual_wave_deriv d hd v 0 (0:ℂ)).comp_ofReal.continuousAt).const_mul _
  have E:normalizer d*waveDef d v 0 (0:ℂ)=1:=by
    rw [wave_at_zero d hd,normalizer]
    have A:(Real.Gamma (d-1):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (by linarith:0<d-1)).ne'
    have B:(Real.Gamma (d-3):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (by linarith:0<d-3)).ne'
    have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    field_simp [A,B,P]
  have J:=H.tendsto
  change Tendsto (fun z:ℝ=>normalizer d*waveDef d v 0 (z:ℂ)) (𝓝 0) (𝓝 (normalizer d*waveDef d v 0 0)) at J
  rw [E] at J
  apply (J.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have Z:(z^d:ℝ)≠0:=(Real.rpow_pos_of_pos (mem_Ioi.mp hz) _).ne'
  unfold smear
  field_simp [show ((z^d:ℝ):ℂ)≠0 by exact_mod_cast Z]
#print axioms actual_radial_KG
#print axioms actual_normalizable_boundary
end AdS5CFT4.Protected.HKLL
