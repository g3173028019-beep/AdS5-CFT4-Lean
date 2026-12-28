import AdS5CFT4.SUSY.HarmonicPairWordAction
/-! Every actual occupation-basis state of the two-singleton
Bargmann/exterior tensor product is a literal ordered creator
word, not a formal independent free word. This provides a
basis on which a genuine coefficientwise angular operator can
be defined without attempting an infinite-dimensional integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset MvPolynomial
open scoped Classical TensorProduct BigOperators
open AdS5CFT4.Perturbative.HarmonicCut (Species)

def bosLeg (q:Bool×BI) : Leg :=
  match q.2 with
  | .inl i => (q.1,Species.a i)
  | .inr i => (q.1,Species.b i)

def ferLeg (q:Bool×Fin 4) : Leg := (q.1,Species.c q.2)

def bosModes (o:Bool×BI→₀ℕ) : List (Bool×BI) :=
  o.support.toList.flatMap (fun q=>List.replicate (o q) q)

def basisWord (o:Occ) : List Leg :=
  (bosModes o.1).map bosLeg ++ List.ofFn (fun k=>ferLeg (readFer o.2 k))

def applyWord : List Leg→PairOp
  | []=>1
  | w::ws=>createOp w*applyWord ws

lemma wordVal_apply (w:List Leg) : wordVal w=applyWord w vacuum := by
  induction w with
  | nil=>rfl
  | cons w ws IH=>simp only [wordVal,applyWord,Module.End.mul_apply,IH]

lemma applyWord_append (v w:List Leg) : applyWord (v++w)=applyWord v*applyWord w := by
  induction v with
  | nil=>simp [applyWord]
  | cons x xs IH=>simp [applyWord,IH,mul_assoc]

lemma bosLeg_create (q:Bool×BI) : createOp (bosLeg q)=BC q.1 q.2 := by
  rcases q with ⟨s,a⟩
  cases a <;> rfl

lemma apply_bos_modes (l:List (Bool×BI)) (p:B BI) (v:F (Fin 4)) :
    applyWord (l.map bosLeg) (p⊗ₜ[ℂ]v)=((l.map fun q=>X q).prod*p)⊗ₜ[ℂ]v := by
  induction l with
  | nil=>simp [applyWord]
  | cons q l IH=>simp [applyWord,bosLeg_create,IH,mul_assoc]

lemma apply_fer_modes (l:List (Bool×Fin 4)) (p:B BI) (v:F (Fin 4)) :
    applyWord (l.map ferLeg) (p⊗ₜ[ℂ]v)=p⊗ₜ[ℂ]((l.map fun q=>ExteriorAlgebra.ι ℂ (basisV q.1 q.2)).prod*v) := by
  induction l with
  | nil=>simp [applyWord]
  | cons q l IH=>simp [applyWord,ferLeg,createOp,IH,mul_assoc]

private lemma flat_bos_prod (o:Bool×BI→₀ℕ) (l:List (Bool×BI)) :
    (((l.flatMap fun q=>List.replicate (o q) q).map fun q=>(X q:B BI)).prod)=
      (l.map fun q=>(X q:B BI)^o q).prod := by
  induction l with
  | nil=>rfl
  | cons q l IH=>simp [List.flatMap_cons,List.map_append,List.map_replicate,List.prod_replicate,IH]

lemma bos_modes_prod (o:Bool×BI→₀ℕ) :
    ((bosModes o).map fun q=>(X q:B BI)).prod=monomial o (1:ℂ) := by
  unfold bosModes
  rw [flat_bos_prod,monic_monomial_eq]
  rw [←List.prod_toFinset _ (Finset.nodup_toList o.support)]
  simp [Finsupp.prod]

theorem actual_basis_word (o:Occ) : wordVal (basisWord o)=basis o := by
  rw [wordVal_apply,basisWord,applyWord_append,Module.End.mul_apply,vacuum]
  rw [show List.ofFn (fun k=>ferLeg (readFer o.2 k))=(List.ofFn (readFer o.2)).map ferLeg by rw [List.map_ofFn];rfl]
  rw [apply_fer_modes,List.map_ofFn,mul_one,apply_bos_modes,bos_modes_prod,mul_one]
  have H:basis o=monomial o.1 (1:ℂ)⊗ₜ[ℂ]exteriorBasis o.2 := by rcases o with ⟨m,s⟩;unfold basis;simp
  rw [H,fer_basis_read,ExteriorAlgebra.ιMulti_apply]
  rfl

theorem basisWord_physical (o:Occ) :
    AdS5CFT4.Perturbative.HarmonicCut.physical (basisWord o) ↔
      weightExp false o=2 ∧ weightExp true o=2 := by
  have H:=physical_actual_word (basisWord o)
  rw [actual_basis_word,physical_basis] at H
  by_cases P:AdS5CFT4.Perturbative.HarmonicCut.physical (basisWord o) <;>
    by_cases Q:weightExp false o=2 ∧ weightExp true o=2 <;> simp [P,Q] at H ⊢
  · exact False.elim (basis.ne_zero o H.symm)
  · exact False.elim (basis.ne_zero o H)

#print axioms actual_basis_word
#print axioms basisWord_physical
end AdS5CFT4.SUSY.HarmonicPair
