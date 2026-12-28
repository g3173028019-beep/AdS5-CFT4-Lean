import AdS5CFT4.Moduli.CoulombComptonWard
/-! Actual scalar-QED tree vertices from the exact original finite
matrix action. Polarize the massive scalar kinetic product, then
take genuine smooth Fourier-mode derivatives at the origin. The
photon polarization is a real local Cartan field; no derivative of
the photon appears in these matter vertices. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge LandauW Complex Finset
open scoped BigOperators

def kinetic(e:ℝ)(A:Space→Smooth)(f g:Smooth):Smooth:=
    -(∑μ:Space,fieldWeight μ*chargedD e A μ f*star (chargedD e A μ g))
def kineticFree(f g:Smooth):Smooth:= -(∑μ:Space,fieldWeight μ*D μ f*star (D μ g))
def cubic(e:ℝ)(A:Space→Smooth)(f g:Smooth):Smooth:=
    fullCharge e*(∑μ:Space,fieldWeight μ*A μ*(D μ f*star g-f*star (D μ g)))
def quartic(e:ℝ)(A:Space→Smooth)(f g:Smooth):Smooth:=
    -(const ((e:ℂ)^2))*(∑μ:Space,fieldWeight μ*(A μ)^2*f*star g)
def seagull(e:ℝ)(A B:Space→Smooth)(f g:Smooth):Smooth:=
    quartic e (fun μ=>A μ+B μ) f g-quartic e A f g-quartic e B f g

theorem actual_kinetic_vertices(e:ℝ)(A:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(f g:Smooth):
    kinetic e A f g=kineticFree f g+cubic e A f g+quartic e A f g:=by
  unfold kinetic kineticFree cubic quartic
  simp_rw [chargedD,star_add,star_mul,star_full_charge,hA]
  rw [←sum_neg_distrib,←sum_neg_distrib,Finset.mul_sum,Finset.mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [←full_charge_squared]
  ring

theorem actual_cubic_mixed(e:ℝ)(A:Space→Smooth)(f g:Smooth):
    cubic e A (f+g) (f+g)-cubic e A f f-cubic e A g g=
      cubic e A f g+cubic e A g f:=by
  unfold cubic D
  simp_rw [map_add,star_add,Finset.mul_sum]
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro μ _;ring

theorem seagull_exact(e:ℝ)(A B:Space→Smooth)(f g:Smooth):
    seagull e A B f g=-(2*const ((e:ℂ)^2))*(∑μ:Space,fieldWeight μ*A μ*B μ*f*star g):=by
  unfold seagull quartic
  simp_rw [Finset.mul_sum]
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl;intro μ _;ring

def lower(p:V4)(μ:Space):ℝ:=eta μ*p μ
def modeLog(p:V4):Smooth:=∑μ:Space,const (Complex.I*(lower p μ:ℂ))*coord μ
def scalarMode(p:V4):Smooth:=expS (modeLog p)
def polarization(ε:V4)(μ:Space):Smooth:=const (lower ε μ:ℂ)

theorem actual_mode_log_jet(p:V4)(μ:Space):
    D μ (modeLog p)=const (Complex.I*(lower p μ:ℂ)):=by
  unfold D modeLog
  rw [map_sum]
  simp only [continuum.leibniz,const,d_constant,zero_mul,zero_add,coord_deriv,mul_ite,mul_one,mul_zero]
  simp

theorem actual_mode_jet(p:V4)(μ:Space):
    D μ (scalarMode p)=const (Complex.I*(lower p μ:ℂ))*scalarMode p:=by
  unfold scalarMode
  rw [show D μ (expS (modeLog p))=expS (modeLog p)*D μ (modeLog p) from actual_exp_deriv μ _,
    actual_mode_log_jet]
  ring

@[simp] theorem eval_const(x:Point)(z:ℂ):ev x (const z)=z:=rfl
@[simp] theorem eval_star(x:Point)(z:Smooth):ev x (star z)=star (ev x z):=rfl
@[simp] theorem eval_coord(x:Point)(μ:Space):ev x (coord μ)=(x μ:ℂ):=rfl

theorem actual_mode_origin(p:V4):ev 0 (scalarMode p)=1:=by
  change Complex.exp (ev 0 (modeLog p))=1
  unfold modeLog
  simp [map_sum,map_mul]

theorem actual_mode_jet_origin(p:V4)(μ:Space):
    ev 0 (D μ (scalarMode p))=Complex.I*(lower p μ:ℂ):=by
  rw [actual_mode_jet,map_mul,eval_const,actual_mode_origin,mul_one]

theorem actual_polarization_real(ε:V4)(μ:Space):star (polarization ε μ)=polarization ε μ:=by
  rw [polarization,star_const,Complex.star_def]
  simp

theorem actual_weight_eval(μ:Space):ev 0 (fieldWeight μ)=(eta μ:ℂ):=by
  by_cases h:μ=0 <;>simp [fieldWeight,lorentzWeight,eta,h]

/-- Direct evaluation of the cubic vertex at actual on-shell scalar
plane-wave jets; p and p' are the covariantly lowered momenta in
the derivatives. The coupling follows the canonical finite trace,
not an independently chosen coefficient. -/
theorem cubic_Fourier(e:ℝ)(p p' ε:V4):
    ev 0 (cubic e (polarization ε) (scalarMode p) (scalarMode p'))=
      ((-e*mdot (p+p') ε:ℝ):ℂ):=by
  unfold cubic
  simp only [map_mul,map_sum,map_sub,eval_star,actual_mode_origin,star_one,
    actual_mode_jet_origin,actual_weight_eval,polarization,eval_const,fullCharge]
  simp only [star_mul,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_one,one_mul]
  unfold mdot lower eta
  simp [Fin.sum_univ_four]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Mixed two-photon contact extraction from the original A² term,
with the same physical polarization and scalar wave factors. -/
theorem contact_Fourier(e:ℝ)(p p' ε ε':V4):
    ev 0 (seagull e (polarization ε) (polarization ε') (scalarMode p) (scalarMode p'))=
      ((-2*e^2*mdot ε ε':ℝ):ℂ):=by
  rw [seagull_exact]
  simp only [map_mul,map_sum,map_neg,map_pow,map_ofNat,eval_const,eval_star,
    actual_mode_origin,star_one,actual_weight_eval,polarization,mul_one]
  unfold mdot lower eta
  simp [Fin.sum_univ_four]
#print axioms actual_kinetic_vertices
#print axioms actual_mode_jet
#print axioms cubic_Fourier
#print axioms contact_Fourier
end AdS5CFT4.Moduli.ScalarPhoton
