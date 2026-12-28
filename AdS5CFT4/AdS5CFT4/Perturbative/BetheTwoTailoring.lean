import AdS5CFT4.Perturbative.BetheTwoSpinNorm
import AdS5CFT4.Perturbative.ThreeMagnonScattering

/-! The selected physical finite spin-chain cut and sewing
notion: two magnons with one assigned to each finite bridge.
The actual ordered positions of their parent are recovered
from the open subchains. The geometric overlaps are derived
from the literal coordinate wave, using uniform one-impurity
descendant bra on each bridge. Length/color normalization
and possible extremal operator mixing for a complete three-
point correlator are separate; this is the finite spin factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheTwo
open Complex Finset
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF phase_pow)
open AdS5CFT4.Perturbative.ThreeMagnon (scatter)

def parentWave(u v S:ℂ)(x y:ℕ):ℂ:=u^x*v^y+S*v^x*u^y

def bridgePair(A B:ℕ)(a:Fin A)(b:Fin B):Sites (A+B):=
  ⟨(⟨a,by have:=a.isLt;have:=b.isLt;omega⟩,
    ⟨A+(b:ℕ),by have:=b.isLt;omega⟩),by have:=a.isLt;change (a:ℕ)<A+(b:ℕ);omega⟩

def sewn(u v S:ℂ)(A B:ℕ):ℂ:=
  ∑a:Fin A,∑b:Fin B,parentWave u v S (bridgePair A B a b).val.1 (bridgePair A B a b).val.2

def finiteGeom(L:ℕ)(z:ℂ):ℂ:=∑ i:Fin L,z^(i:ℕ)

theorem finite_geom_eval(L:ℕ)(z:ℂ)(hz:z≠1):
    finiteGeom L z=(z^L-1)/(z-1):=by
  unfold finiteGeom
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>z^i) L]
  apply (eq_div_iff (sub_ne_zero.mpr hz)).2
  exact geom_sum_mul z L

theorem split_wave(u v S:ℂ)(A B:ℕ)(a:Fin A)(b:Fin B):
    parentWave u v S (bridgePair A B a b).val.1 (bridgePair A B a b).val.2=
      v^A*(u^(a:ℕ)*v^(b:ℕ))+S*u^A*(v^(a:ℕ)*u^(b:ℕ)):=by
  unfold bridgePair parentWave
  simp only [pow_add]
  ring

theorem sewn_factorizations(u v S:ℂ)(A B:ℕ):
    sewn u v S A B=v^A*finiteGeom A u*finiteGeom B v+
      S*u^A*finiteGeom A v*finiteGeom B u:=by
  unfold sewn finiteGeom
  simp_rw [split_wave,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem sewn_closed(u v S:ℂ)(A B:ℕ)(hu:u≠1)(hv:v≠1):
    sewn u v S A B=
      v^A*((u^A-1)/(u-1))*((v^B-1)/(v-1))+
      S*u^A*((v^A-1)/(v-1))*((u^B-1)/(u-1)):=by
  rw [sewn_factorizations,finite_geom_eval A u hu,finite_geom_eval A v hv,
    finite_geom_eval B u hu,finite_geom_eval B v hv]

theorem true_opposite_wave(z:ℂ)(Z:z≠0)(x y:ℕ)(hxy:x<y):
    parentWave z z⁻¹ z⁻¹ x y=modeF z (y-x-1):=by
  rw [phase_pow Z]
  unfold parentWave
  let r:=y-x-1
  have E:y=x+1+r:=by unfold r;omega
  change z^x*(z⁻¹)^y+z⁻¹*(z⁻¹)^x*z^y=z^r+(z⁻¹)^r*z⁻¹
  rw [E,pow_add,pow_add,pow_add,pow_add,pow_one,pow_one]
  have C:z^x*(z⁻¹)^x=1:=by rw [←mul_pow,mul_inv_cancel₀ Z,one_pow]
  have C':(z⁻¹)^x*z^x=1:=by rw [mul_comm,C]
  calc _=(z^x*(z⁻¹)^x)*z⁻¹*(z⁻¹)^r+((z⁻¹)^x*z^x)*(z⁻¹*z)*z^r:=by ring
       _=_:=by rw [C,C',inv_mul_cancel₀ Z];ring

theorem contact_matches_wave(J:ℕ)(z:ℂ)(Z:z≠0)(N:z≠1)(p:Sites (J+2)):
    parentWave z z⁻¹ (scatter z z⁻¹) p.val.1 p.val.2=siteWave J z p:=by
  have S:scatter z z⁻¹=z⁻¹:=by
    unfold scatter AdS5CFT4.Perturbative.ThreeMagnon.D
    rw [mul_inv_cancel₀ Z,inv_mul_cancel₀ Z]
    have C:1+1-2*z≠0:=by intro E;apply N;linear_combination -E/2
    field_simp [Z,C]
    ring
  rw [S,true_opposite_wave z Z _ _ (by exact p.property)]
  rfl

theorem sewn_22(z:ℂ)(Z:z≠0)(per:z^3=1)(N:z≠1):
    sewn z z⁻¹ z⁻¹ 2 2=2*z:=by
  have I:z⁻¹=z^2:=by
    calc z⁻¹=z⁻¹*1:=by rw [mul_one]
      _=z⁻¹*z^3:=by rw [per]
      _=z^2:=by field_simp [Z]
  have P:z^2+z+1=0:=by
    have H:(z-1)*(z^2+z+1)=0:=by linear_combination per
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr N)
  have Q:(z⁻¹)^2=z:=by
    rw [I,←pow_mul]
    norm_num
    rw [show 4=3+1 by decide,pow_succ,per,one_mul]
  have R:z⁻¹*z^2=z:=by field_simp [Z]
  have B:(1+z)*(1+z⁻¹)=1:=by
    rw [I]
    linear_combination P+per
  rw [sewn_factorizations]
  unfold finiteGeom
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  rw [Q,R]
  calc _=z*((1+z)*(1+z⁻¹))+z*((1+z)*(1+z⁻¹)):=by ring
       _=_:=by rw [B];ring

theorem normalized_22(z:ℂ)(h:‖z‖=1)(per:z^3=1)(N:z≠1):
    ‖sewn z z⁻¹ z⁻¹ 2 2‖^2/(4*siteNorm 2 z)=1/12:=by
  have Z:z≠0:=by intro E;rw [E,norm_zero] at h;norm_num at h
  have nz:z^2≠1:=by
    intro E
    apply N
    have H:z^3=z^2*z:=by ring
    rw [per,E,one_mul] at H
    exact H.symm
  rw [sewn_22 z Z per N,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,h,true_periodic_norm 2 z h per nz]
  norm_num
def uniformBraNorm(A B:ℕ):ℝ:=∑a:Fin A,∑b:Fin B,‖(1:ℂ)‖^2

theorem uniform_bra_count(A B:ℕ):uniformBraNorm A B=(A:ℝ)*B:=by
  unfold uniformBraNorm
  simp

open AdS5CFT4.Perturbative.BMN (momentum momentum_period angle) in
theorem actual_sample_22:
    let z:=momentum 2 1
    ‖sewn z z⁻¹ z⁻¹ 2 2‖^2/(uniformBraNorm 2 2*siteNorm 2 z)=1/12:=by
  dsimp only
  have Z:‖momentum 2 1‖=1:=by
    unfold momentum
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have P:=momentum_period 2 1
  have N:momentum 2 1≠1:=by
    intro E
    have H:=AdS5CFT4.Perturbative.BMN.TwoLoop.nondegenerate (J:=2) (m:=1) (by decide) (by decide)
    exact H (by simp [E])
  rw [uniform_bra_count]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num]
  exact normalized_22 _ Z P N
#print axioms sewn_factorizations
#print axioms contact_matches_wave
#print axioms normalized_22
#print axioms actual_sample_22
end AdS5CFT4.Perturbative.BetheTwo
