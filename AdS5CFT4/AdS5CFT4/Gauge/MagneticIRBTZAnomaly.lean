import AdS5CFT4.Gauge.MagneticIRBTZCartan

/-! Magnetic two-plane compactification on a rectangular torus of
coordinate area A (or density as area→∞). Use an even flux sector
for each unit SO(2) rotation to make all half-integral Weyl charges
integral in the index.  The previously verified SO(6) spinor weights
and 4d→2d signed Dirac index are the microscopic inputs, not a
postulated match to the bulk CS mass.  Physical source is A_bulk/L. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR
open Real Matrix

/-- Four actual chiral weight triples in the previously checked spin
representation (Protected.Cartan.weights). -/
def w (s:Fin 4) (i:Fin 3) : ℝ :=
  (1/2)*((!![1,1,1;1,-1,-1;-1,1,-1;-1,-1,1]:Matrix (Fin 4) (Fin 3) ℝ) s i)

def signedIndex (M:ℤ) (s:Fin 4) : ℝ := (2*(M:ℝ))*∑i:Fin 3,w s i

theorem actual_indices (M:ℤ) :
    (fun s=>signedIndex M s)=![3*(M:ℝ),-(M:ℝ),-(M:ℝ),-(M:ℝ)] := by
  funext s
  fin_cases s <;>norm_num [signedIndex,w,Fin.sum_univ_three] <;>ring

def indexLevel (d:ℕ) (M:ℤ) (i j:Fin 3) : ℝ :=
  (d:ℝ)*∑s:Fin 4,signedIndex M s*w s i*w s j

theorem actual_level (d:ℕ) (M:ℤ) (i j:Fin 3) :
    indexLevel d M i j = if i=j then 0 else (M:ℝ)*d := by
  unfold indexLevel
  simp_rw [congrFun (actual_indices M)]
  fin_cases i <;>fin_cases j <;>norm_num [w,Fin.sum_univ_four] <;>ring_nf <;> simp

theorem gravitational_trace (M:ℤ) : (∑s:Fin 4,signedIndex M s)=0 := by
  simp_rw [congrFun (actual_indices M)]
  norm_num [Fin.sum_univ_four]
  ring

/-- Actual reduced kinetic prefactor for unit source, i.e. the constant
plane determinant factor W and independent five-dimensional L/g5².
This is the coefficient K=1/g3². -/
def Kinetic (A W L invG:ℝ) : ℝ := A*W*invG/L

def mixing (B W:ℝ) (i j:Fin 3) : ℝ := if i=j then 0 else B/W

/-- Independent index-vs-CS level matching, with the already checked
D3 inverse vector coupling as explicit input (KKVectorSourceUnit).
B is the single Cartan bulk magnetic field, not the equal-plane
canonical norm √3 B. -/
theorem planar_level_match {A W L invG B:ℝ} (hL:0<L) (hW:0<W) (N:ℕ) (M:ℤ)
    (flux:B*A/L=2*π*(2*(M:ℝ))) (coupling:invG=(N:ℝ)^2/(8*π^2))
    (i j:Fin 3) :
    2*π*Kinetic A W L invG*mixing B W i j=indexLevel (N^2) M i j := by
  rw [Kinetic,mixing,actual_level,coupling]
  split_ifs
  · ring
  · push_cast
    field_simp [hL.ne',hW.ne',pi_ne_zero] at flux ⊢
    rw [flux]
    ring

theorem finite_color_gap {N:ℕ} (hN:0<N) (M:ℤ) (i j:Fin 3) :
    indexLevel (N^2) M i j-indexLevel (N^2-1) M i j =
      if i=j then 0 else M := by
  rw [actual_level,actual_level]
  push_cast
  have h:1≤N^2:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hN))
  rw [Nat.cast_sub h]
  push_cast
  split_ifs <;>ring

#print axioms actual_indices
#print axioms actual_level
#print axioms planar_level_match
#print axioms finite_color_gap
end AdS5CFT4.Gauge.MagneticIR
