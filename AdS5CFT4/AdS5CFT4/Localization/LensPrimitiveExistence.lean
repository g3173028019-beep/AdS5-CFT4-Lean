import AdS5CFT4.Localization.LensPrimitiveFlat
/-! Conversely realize each permitted primitive flat sector by
actual determinant-one unitary clock-shift representatives.
Normalize the determinants rather than imposing a phase convention
for a chosen primitive root. The obstruction is therefore necessary
and sufficient for existence within this selected sector. -/
open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.LensPrimitive
open BetaMatrix BetaOrbit BetaMoment

lemma det_norm{n:ℕ}(A:MatC (n+1))(U:twoSidedUnitary A):‖A.det‖=1:=by
  have E:A.det*conj A.det=1:=by
    change A.det*star A.det=1
    rw [←Matrix.det_conjTranspose,←Matrix.det_mul,U.1,Matrix.det_one]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at E
  have P:‖A.det‖^2=1:=by exact_mod_cast E
  nlinarith [norm_nonneg A.det]
lemma unit_scaled{N:ℕ}(A:MatC N)(U:twoSidedUnitary A)(z:ℂ)(Z:‖z‖=1):
    twoSidedUnitary (z •A):=by
  unfold twoSidedUnitary
  rw [Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,U.1,U.2]
  change (conj z*z) • (1:MatC N)=1 ∧ (z*conj z) • (1:MatC N)=1
  rw [mul_comm (conj z) z,scalar_unit Z,one_smul]
  exact ⟨rfl,rfl⟩
lemma determinant_normalized(n:ℕ)(A:MatC (n+1))(U:twoSidedUnitary A):
    ∃a:ℂ,‖a‖=1 ∧ SU (a • A):=by
  obtain ⟨a,E⟩:=IsAlgClosed.exists_pow_nat_eq (A.det⁻¹) (by omega:0<n+1)
  have D:=det_norm A U
  have P:‖a‖^(n+1)=1:=by rw [←norm_pow,E,norm_inv,D,inv_one]
  have Z:= (pow_eq_one_iff_of_nonneg (norm_nonneg a) (Nat.succ_ne_zero n)).mp P
  refine ⟨a,Z,unit_scaled A U a Z,?_⟩
  rw [Matrix.det_smul,Fintype.card_fin,E,inv_mul_cancel₀ (by
    rw [←norm_ne_zero_iff,D];norm_num)]
theorem actual_exists(n:ℕ){q:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    ∃g h:MatC (n+1),SU g∧SU h∧g*h=q •(h*g):=by
  obtain ⟨a,_,G⟩:=determinant_normalized n (clockSeed n q) (clock_seed_unitary n Q)
  obtain ⟨b,_,H⟩:=determinant_normalized n (shiftSeed n) (shift_seed_unitary n)
  exact ⟨a •clockSeed n q,b •shiftSeed n,G,H,scaled_relation (clock_shift n Q) a b⟩
theorem flat_exists_iff(n r:ℕ){q μ:ℂ}(Q:IsPrimitiveRoot q (n+1)):
    (∃g h:MatC (n+1),SU g∧SU h∧g*h=q •(h*g)∧g^r=μ •(1:MatC (n+1)))↔
      ∃k:ℕ,r=(n+1)*k ∧ μ=((-1:ℂ)^n)^k:=by
  constructor
  · rintro ⟨g,h,G,H,R,F⟩
    have M:μ≠0:=by
      intro E
      rw [E,zero_smul] at F
      have P:twoSidedUnitary (g^r):=unit_pow G.1 r
      have D:=P.1
      rw [F,Matrix.conjTranspose_zero,zero_mul] at D
      exact zero_ne_one D
    exact actual_cycle n r g h Q G H R M F
  · rintro ⟨k,rfl,rfl⟩
    obtain ⟨g,h,G,H,R⟩:=actual_exists n Q
    refine ⟨g,h,G,H,R,?_⟩
    rw [pow_mul,first_power n g h Q G H.1 R,smul_pow,one_pow]
#print axioms determinant_normalized
#print axioms flat_exists_iff
end AdS5CFT4.Localization.LensPrimitive
