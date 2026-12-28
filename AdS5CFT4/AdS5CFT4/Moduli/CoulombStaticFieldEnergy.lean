import AdS5CFT4.Moduli.CoulombStaticScalarCharge
/-! Canonical electrostatic fields and mass-sourced scalar fields:
solve each real Fourier mode by exact positive square completion.
No assumption about spin-dependent terms or the all-loop potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Finset
open scoped BigOperators

def scalarEnergy(k2 J φ:ℝ):ℝ:=k2*φ^2/2+J*φ

theorem scalar_complete {k2:ℝ}(h:0<k2)(J φ:ℝ):
    scalarEnergy k2 J φ=k2/2*(φ+J/k2)^2-J^2/(2*k2):=by
  unfold scalarEnergy
  field_simp <;>ring

theorem scalar_minimum {k2:ℝ}(h:0<k2)(J φ:ℝ):
    scalarEnergy k2 J (-J/k2)=-J^2/(2*k2) ∧
    -J^2/(2*k2)≤scalarEnergy k2 J φ:=by
  constructor
  · rw [scalar_complete h];ring
  · rw [scalar_complete h]
    have P : 0≤k2/2*(φ+J/k2)^2:=by positivity
    calc
      _=0-J^2/(2*k2):=by ring
      _≤_:=sub_le_sub_right P _

abbrev K3:=Fin 3→ℝ
def electricLong(k:K3)(ρ:ℝ):K3:=fun i=>ρ/(dot k k)*k i

theorem gauss_long(k:K3)(ρ:ℝ)(h:0<dot k k):
    dot k (electricLong k ρ)=ρ:=by
  unfold dot electricLong
  calc
    (∑ i, k i*(ρ/dot k k*k i))=(ρ/dot k k)*(∑ i,k i*k i):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    _=ρ:=div_mul_cancel₀ ρ h.ne'

def electricEnergy(E:K3):ℝ:=dot E E/2

theorem electric_complete(k E:K3)(ρ:ℝ)(h:0<dot k k)(G:dot k E=ρ):
    electricEnergy E=ρ^2/(2*dot k k)+
      (∑ i,(E i-electricLong k ρ i)^2)/2:=by
  have D: (∑ i,(E i-electricLong k ρ i)^2)=
      dot E E-2*(ρ/dot k k)*dot k E+(ρ/dot k k)^2*dot k k:=by
    unfold electricLong dot
    simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [D,G,electricEnergy]
  field_simp <;>ring

theorem electric_minimum(k E:K3)(ρ:ℝ)(h:0<dot k k)(G:dot k E=ρ):
    electricEnergy (electricLong k ρ)=ρ^2/(2*dot k k) ∧
      ρ^2/(2*dot k k)≤electricEnergy E:=by
  constructor
  · rw [electric_complete k _ ρ h (gauss_long k ρ h)]
    simp
  · rw [electric_complete k E ρ h G]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg (fun i _=>sq_nonneg _)) (by norm_num))

/-- Real cosine/sine source pairs. The cross term after removing the
two coincident self energies is fixed by phase separation. -/
def modeReadout(k2 Q a:ℝ):ℝ:=((Q*Real.cos a)^2+(Q*Real.sin a)^2)/(2*k2)
def pairReadout(k2 Q P a b:ℝ):ℝ:=
    ((Q*Real.cos a+P*Real.cos b)^2+(Q*Real.sin a+P*Real.sin b)^2)/(2*k2)

theorem cross_mode {k2:ℝ}(h:0<k2)(Q P a b:ℝ):
    pairReadout k2 Q P a b-modeReadout k2 Q a-modeReadout k2 P b=
      (Q*P/k2)*Real.cos (a-b):=by
  rw [Real.cos_sub]
  unfold pairReadout modeReadout
  field_simp <;>ring

theorem opposite_sign_fields {k2:ℝ}(h:0<k2)(Q P S T a b:ℝ):
    (pairReadout k2 Q P a b-modeReadout k2 Q a-modeReadout k2 P b)-
    (pairReadout k2 S T a b-modeReadout k2 S a-modeReadout k2 T b)=
      (Q*P-S*T)/k2*Real.cos (a-b):=by
  rw [cross_mode h,cross_mode h]
  ring

#print axioms scalar_minimum
#print axioms electric_minimum
#print axioms cross_mode
#print axioms opposite_sign_fields
end AdS5CFT4.Moduli.StaticForce
