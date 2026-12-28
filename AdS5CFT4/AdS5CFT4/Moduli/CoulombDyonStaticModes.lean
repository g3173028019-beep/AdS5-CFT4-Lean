import AdS5CFT4.Moduli.CoulombDyonStaticCharge
import AdS5CFT4.Moduli.CoulombStaticPotential
/-! Independent actual electric and magnetic Gauss constrained mode
energies, then the original real two-source cross term together
with the sourced scalar gradient. The θ dependence enters the
physical electric charge, not an extra E·B energy term. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonStatic
open UpperHalfPlane StaticForce Real Finset
open AdS5CFT4.Protected.ScalarKL
open scoped BigOperators
def emEnergy(E B:K3):ℝ:=electricEnergy E+electricEnergy B
theorem em_gauss_minimum(k:K3)(e m:ℝ)(E B:K3)(h:0<dot k k)
 (hE:dot k E=e)(hB:dot k B=m):
 emEnergy (electricLong k e) (electricLong k m)=(e^2+m^2)/(2*dot k k) ∧
 (e^2+m^2)/(2*dot k k)≤emEnergy E B:=by
 obtain ⟨Re,Le⟩:=electric_minimum k E e h hE
 obtain ⟨Rm,Lm⟩:=electric_minimum k B m h hB
 unfold emEnergy
 constructor
 · rw [Re,Rm]
   ring
 · have H:=add_le_add Le Lm
   convert H using 1 <;>ring
def dyonCrossCharge{N:ℕ}(g:ℝ)(τ:ℍ)(c d:Charge)(x:Positions N)(a b e f:Fin N):ℝ:=
 dot (electricSource g τ c a b) (electricSource g τ d e f)+
 dot (magneticSource g c a b) (magneticSource g d e f)-
 ∑i:Fin N,∑I:Fin 6,scalarSource g τ c x a b i I*scalarSource g τ d x e f i I
def dynamicalModeCross{N:ℕ}(g:ℝ)(τ:ℍ)(c d:Charge)(x:Positions N)(a b e f:Fin N)
 (k2 s t:ℝ):ℝ:=
 (∑i:Fin N,crossReadout k2 (electricSource g τ c a b i) (electricSource g τ d e f i) s t)+
 (∑i:Fin N,crossReadout k2 (magneticSource g c a b i) (magneticSource g d e f i) s t)-
 (∑i:Fin N,∑I:Fin 6,crossReadout k2 (scalarSource g τ c x a b i I) (scalarSource g τ d x e f i I) s t)
theorem actual_dyon_mode_cross{N:ℕ}(g:ℝ)(τ:ℍ)(c d:Charge)(x:Positions N)(a b e f:Fin N)
 {k2:ℝ}(h:0<k2)(s t:ℝ):
 dynamicalModeCross g τ c d x a b e f k2 s t=dyonCrossCharge g τ c d x a b e f/k2*Real.cos (s-t):=by
 unfold dynamicalModeCross crossReadout
 simp only [cross_mode h,←sum_mul,←sum_div]
 unfold dyonCrossCharge dot
 ring
def dyonPotential{N:ℕ}(g:ℝ)(τ:ℍ)(c d:Charge)(x:Positions N)(a b e f:Fin N)(X:P3):ℝ:=
 dyonCrossCharge g τ c d x a b e f*staticGreen X
#print axioms em_gauss_minimum
#print axioms actual_dyon_mode_cross
end AdS5CFT4.Moduli.DyonStatic
