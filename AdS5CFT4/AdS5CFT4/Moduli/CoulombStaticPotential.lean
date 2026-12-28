import AdS5CFT4.Moduli.CoulombStaticFieldEnergy
import AdS5CFT4.Moduli.CoulombStaticGreen
/-! Leading static W worldline interaction on a commuting vacuum:
the actual canonical photon Gauss source and scalar mass-gradient
source couple to opposite-sign static Fourier energies. Their
regulated Green energy is the cross term, not a self-energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Finset
open AdS5CFT4.Protected.ScalarKL
open scoped BigOperators

def crossCharge {N:ℕ}(g:ℝ)(x:Positions N)(a b c d:Fin N):ℝ:=
  dot (photonCharge g a b) (photonCharge g c d)-
    ∑ i,∑ I,scalarCharge g x a b i I*scalarCharge g x c d i I

def crossReadout(k2 Q P s t:ℝ):ℝ:=
  pairReadout k2 Q P s t-modeReadout k2 Q s-modeReadout k2 P t

theorem total_mode_interaction {N:ℕ}{k2:ℝ}(h:0<k2)(g:ℝ)(x:Positions N)
    (a b c d:Fin N)(s t:ℝ):
    (∑ i:Fin N,crossReadout k2 (photonCharge g a b i) (photonCharge g c d i) s t)-
    (∑ i:Fin N,∑ I:Fin 6,crossReadout k2 (scalarCharge g x a b i I) (scalarCharge g x c d i I) s t)=
      crossCharge g x a b c d/k2*Real.cos (s-t):=by
  simp only [crossReadout,cross_mode h,←sum_mul,←sum_div]
  unfold crossCharge dot
  ring

def potential {N:ℕ}(g:ℝ)(x:Positions N)(a b c d:Fin N)(X:P3):ℝ:=
  crossCharge g x a b c d*staticGreen X

theorem root_potential {N:ℕ}(g:ℝ)(x:Positions N)(a b c d:Fin N){X:P3}(Xn:X≠0):
    potential g x a b c d X=
      (g^2/(4*Real.pi*‖X‖))*dot (root a b) (root c d)*
        (1-dot (unitD (displacement x a b)) (unitD (displacement x c d))):=by
  rw [potential,crossCharge,photon_dot,scalar_source_product,staticGreen_exact Xn]
  ring

theorem same_root_no_static_force {N:ℕ}(g:ℝ)(x:Positions N)(a b:Fin N)
    (h:displacement x a b≠0){X:P3}(Xn:X≠0):
    potential g x a b a b X=0:=by
  rw [root_potential g x _ _ _ _ Xn,unitD_sq h]
  ring

theorem opposite_root_attraction {N:ℕ}(g:ℝ)(x:Positions N){a b:Fin N}
    (ne:a≠b)(h:displacement x a b≠0){X:P3}(Xn:X≠0):
    potential g x a b b a X= -4*g^2/(4*Real.pi*‖X‖):=by
  rw [root_potential g x _ _ _ _ Xn,root_reverse a b]
  have E:displacement x b a=fun I=> -displacement x a b I:=by
    ext I;unfold displacement;ring
  rw [E,unitD_reverse]
  have neg_dot {ι:Type}[Fintype ι](v:ι→ℝ):dot v (fun i=> -v i)= -dot v v:=by
    simp [dot,mul_neg,sum_neg_distrib]
  rw [neg_dot,neg_dot,root_squared ne,unitD_sq h]
  ring

theorem disjoint_root_zero {N:ℕ}(g:ℝ)(x:Positions N){a b c d:Fin N}
    (ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d){X:P3}(Xn:X≠0):
    potential g x a b c d X=0:=by
  rw [root_potential g x _ _ _ _ Xn,root_orthogonal ac ad bc bd]
  ring

#print axioms total_mode_interaction
#print axioms root_potential
#print axioms same_root_no_static_force
#print axioms opposite_root_attraction
#print axioms disjoint_root_zero
end AdS5CFT4.Moduli.StaticForce
