import AdS5CFT4.Perturbative.DynamicShortCycle
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The entire 7|6 free short multiplet at cyclic length two

Three bosonic and two fermionic singleton flavors. Graded color cyclicity
is the actual trace relation already checked for the pure fermion component;
here it gives an explicit linear coordinate model of all cyclic pair words.
The full planar graded exchange H₂ kills this space. Only its antisymmetric
fermion singlet undergoes the leading length-changing mixing calculated above.
This identifies the short word multiplet, not the full interacting PSU(2,2|4)
representation or its nonperturbative protection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DynamicShort
abbrev Flavor := Fin 3 ⊕ Fin 2
abbrev PairWave := Flavor → Flavor → ℝ
abbrev Coordinates := (Fin 6 → ℝ) × ((Fin 3 → Fin 2 → ℝ) × ℝ)

def sign (a b:Flavor) : ℝ :=
  match a,b with
  | .inr _,.inr _=> -1
  | _,_=>1

def P : PairWave →ₗ[ℝ] PairWave where
  toFun f a b:=sign a b*f b a
  map_add' f h:=by funext a b;simp [mul_add]
  map_smul' r f:=by funext a b;simp;ring

abbrev cyclicSpace := LinearMap.ker ((LinearMap.id:PairWave→ₗ[ℝ]PairWave)-P)

theorem cyclic_iff (f:PairWave) : f∈cyclicSpace ↔ ∀ a b,f a b=sign a b*f b a := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h a b
    have H:=congrFun (congrFun h a) b
    exact sub_eq_zero.mp H
  · intro h
    funext a b
    exact sub_eq_zero.mpr (h a b)

def scalarPair (c:Fin 6→ℝ) (a b:Fin 3) : ℝ :=
  if a=0 then (if b=0 then c 0 else if b=1 then c 1 else c 2)
  else if a=1 then (if b=0 then c 1 else if b=1 then c 3 else c 4)
  else if b=0 then c 2 else if b=1 then c 4 else c 5

def reconstruct (v:Coordinates) : PairWave := fun a b=>match a,b with
  | .inl i,.inl j=>scalarPair v.1 i j
  | .inl i,.inr α=>v.2.1 i α
  | .inr α,.inl i=>v.2.1 i α
  | .inr α,.inr β=>v.2.2*eps2 α β

theorem reconstruct_cyclic (v:Coordinates) : reconstruct v∈cyclicSpace := by
  rw [cyclic_iff]
  intro a b
  rcases a with i|α <;> rcases b with j|β
  · fin_cases i <;> fin_cases j <;> simp [reconstruct,scalarPair,sign]
  · simp [reconstruct,sign]
  · simp [reconstruct,sign]
  · simp only [reconstruct,sign,antisymF α β];ring

def readCoords (f:PairWave) : Coordinates :=
  (![f (.inl 0) (.inl 0),f (.inl 0) (.inl 1),f (.inl 0) (.inl 2),
     f (.inl 1) (.inl 1),f (.inl 1) (.inl 2),f (.inl 2) (.inl 2)],
    (fun i α=>f (.inl i) (.inr α),f (.inr 0) (.inr 1)))

theorem coords_roundtrip (v:Coordinates) : readCoords (reconstruct v)=v := by
  apply Prod.ext
  · funext i;fin_cases i <;> simp [readCoords,reconstruct,scalarPair]
  · apply Prod.ext
    · funext i α;rfl
    · simp [readCoords,reconstruct,eps2]

theorem word_roundtrip (f:PairWave) (h:f∈cyclicSpace) : reconstruct (readCoords f)=f := by
  rw [cyclic_iff] at h
  funext a b
  rcases a with i|α <;> rcases b with j|β
  · have h10:=h (.inl 1) (.inl 0)
    have h20:=h (.inl 2) (.inl 0)
    have h21:=h (.inl 2) (.inl 1)
    simp [sign] at h10 h20 h21
    fin_cases i <;> fin_cases j <;> simp [reconstruct,readCoords,scalarPair,h10,h20,h21]
  · rfl
  · have H:=h (.inr α) (.inl j)
    simpa [reconstruct,readCoords,sign] using H.symm
  · have H00:=h (.inr 0) (.inr 0)
    have H11:=h (.inr 1) (.inr 1)
    have H10:=h (.inr 1) (.inr 0)
    simp [sign] at H00 H11 H10
    fin_cases α <;> fin_cases β <;> simp [reconstruct,readCoords,eps2] <;> linarith

def coordinateEquiv : cyclicSpace ≃ₗ[ℝ] Coordinates where
  toFun f:=readCoords f
  invFun v:=⟨reconstruct v,reconstruct_cyclic v⟩
  left_inv f:=Subtype.ext (word_roundtrip f f.property)
  right_inv:=coords_roundtrip
  map_add' f g:=by
    apply Prod.ext
    · funext i;fin_cases i <;> rfl
    · rfl
  map_smul' r f:=by
    apply Prod.ext
    · funext i;fin_cases i <;> rfl
    · rfl

theorem graded_short_dimension : Module.finrank ℝ cyclicSpace=13 := by
  rw [coordinateEquiv.finrank_eq]
  unfold Coordinates
  norm_num [Module.finrank_prod,Module.finrank_pi_fintype]

abbrev evenCoords := (Fin 6→ℝ) × ℝ
abbrev oddCoords := Fin 3→Fin 2→ℝ
theorem parity_dimensions :
    Module.finrank ℝ evenCoords=7 ∧ Module.finrank ℝ oddCoords=6 := by
  norm_num [evenCoords,oddCoords,Module.finrank_prod,Module.finrank_pi_fintype]

/-- Both cyclic bonds of the true graded exchange are represented. -/
def H2Pair : PairWave→ₗ[ℝ]PairWave := (2:ℝ) • (LinearMap.id-P)
theorem all_H2_protected (f:cyclicSpace) : H2Pair f=0 := by
  change (2:ℝ) • (((LinearMap.id:PairWave→ₗ[ℝ]PairWave)-P) f)=0
  rw [LinearMap.mem_ker.mp f.property,smul_zero]

end AdS5CFT4.Perturbative.DynamicShort
#print axioms AdS5CFT4.Perturbative.DynamicShort.graded_short_dimension
#print axioms AdS5CFT4.Perturbative.DynamicShort.all_H2_protected
