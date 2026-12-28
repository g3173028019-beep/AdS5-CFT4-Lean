import AdS5CFT4.Protected.GlobalCoulombGauss
import AdS5CFT4.Protected.GlobalQuarticFock
/-! Selected direct longitudinal Coulomb matrix element in a
single charged s-wave occupation mode. Normal ordering the square
of the charge number operator removes the self term; no virtual
transverse excitations, antiparticle sector or additional KK
interactions are included. The charge k and physical g5²/L
are independently determined geometrically. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real MeasureTheory GlobalQuartic
open scoped Interval

def normalChargeSquare(f:State):State:=ad (ad (a (a f)))
def chargeRead(m:ℕ):ℝ:=read m (normalChargeSquare (basis m))

theorem actual_number_square(m:ℕ):chargeRead m=(m:ℝ)*((m:ℝ)-1):=by
 rw [chargeRead,actual_read]
 cases m with
 | zero=>simp [normalChargeSquare,a,ad,basis]
 | succ m=>
   cases m with
   | zero=>simp [normalChargeSquare,a,ad,basis]
   | succ r=>
     simp only [normalChargeSquare,a,ad,basis,Nat.succ_ne_zero,if_neg,Nat.succ_sub_one,
        Nat.add_sub_cancel,Nat.cast_succ,if_pos rfl,if_false,if_true,mul_one]
     rw [show sqrt ((r:ℝ)+1+1)*(sqrt ((r:ℝ)+1)*(sqrt ((r:ℝ)+1)*sqrt ((r:ℝ)+1+1)))=
         (sqrt ((r:ℝ)+1+1))^2*(sqrt ((r:ℝ)+1))^2 by ring,
         sq_sqrt (by positivity),sq_sqrt (by positivity)]
     ring

/-- Direct pair energy from the genuine classical Gauss integration,
with actual normal-ordered charge occupation coefficient. -/
def pairEnergy(L c:ℝ)(k n m:ℕ):ℝ:=
 chargeRead m*(∫ x in (0:ℝ)..1,electricDensity L c k n x)

theorem physical_pair{L c:ℝ}(hL:0<L)(hc:0<c)(k n:ℕ):
 pairEnergy L c k n 0=0∧pairEnergy L c k n 1=0∧
 pairEnergy L c k n 2=c*(k:ℝ)^2/(angularArea*L)*(((n:ℝ)+1)^2/(2*(2*(n:ℝ)+3))):=by
 simp only [pairEnergy,actual_number_square,physical_electric_energy hL hc,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
 norm_num
 field_simp [area_pos.ne',hL.ne',show 2*(n:ℝ)+3≠0 by positivity] <;>ring

/-- The highest selected scalar KK has Δ=k+4, i.e. n=k+2.
D3 geometric flux normalization is c/L=8π²/N², as previously
independently derived. The energy is in dimensionless global time. -/
theorem direct_KK_energy{L c:ℝ}(hL:0<L)(hc:0<c){N:ℕ}(hN:0<N)
 (normalization:c=8*π^2*L/(N:ℝ)^2)(k:ℕ):
 pairEnergy L c k (k+2) 2=2*(k:ℝ)^2*((k:ℝ)+3)^2/((2*(k:ℝ)+7)*(N:ℝ)^2):=by
 rw [(physical_pair hL hc k (k+2)).2.2,normalization]
 unfold angularArea
 push_cast
 field_simp [pi_ne_zero,hL.ne',show (N:ℝ)≠0 by exact_mod_cast hN.ne',
     show 2*((k:ℝ)+2)+3≠0 by positivity,show 2*(k:ℝ)+7≠0 by positivity]
 ring

#print axioms actual_number_square
#print axioms physical_pair
#print axioms direct_KK_energy
end AdS5CFT4.Protected.GlobalCoulomb
