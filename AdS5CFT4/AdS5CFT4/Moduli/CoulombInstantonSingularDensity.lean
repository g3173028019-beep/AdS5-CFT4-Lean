import AdS5CFT4.Moduli.CoulombInstantonCurvature
/-! True self-dual singular connection has the same measured
regular-domain BPST field-strength norm as the independently
checked regular gauge. The identity uses physical small color
and Euclidean spacetime contractions. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
open Real Finset
open scoped BigOperators

theorem actual_reflected_eta_norm(x:X)(a:Fin 3):
    (∑i:Fin 4,∑j:Fin 4,(n2 x*barEta a i j+2*radialAnti x a i j)^2)=4*(n2 x)^2:=by
  fin_cases a <;>norm_num [n2,radialAnti,barLine,barEta,eta,eps,Fin.ofNat,Fin.sum_univ_four] <;>ring

def singularSumF2(ρ:ℝ)(x:X):ℝ:=∑a:Fin 3,∑i:Fin 4,∑j:Fin 4,(singularF ρ x a i j)^2

theorem actual_singular_density {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x):
    singularSumF2 ρ x=192*ρ^4/(D ρ x)^4:=by
  have E(a:Fin 3)(i j:Fin 4):
      singularF ρ x a i j=(-4*ρ^2/((D ρ x)^2*n2 x))*(n2 x*barEta a i j+2*radialAnti x a i j):=by
    rw [actual_singular_curvature rp x xp]
    field_simp [xp.ne'] <;>ring
  unfold singularSumF2
  simp_rw [E,mul_pow,←Finset.mul_sum,actual_reflected_eta_norm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp [xp.ne',(dpos rp x).ne']
  ring

theorem actual_singular_equals_regular {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x):
    singularSumF2 ρ x=sumF2 ρ x:=by
  rw [actual_singular_density rp x xp,actual_density rp]

#print axioms actual_reflected_eta_norm
#print axioms actual_singular_density
#print axioms actual_singular_equals_regular
end AdS5CFT4.Moduli.CoulombInstanton
