import AdS5CFT4.Perturbative.SL2GeneralABAState
import AdS5CFT4.SUSY.DoubletonScalarTower
import AdS5CFT4.SUSY.WordQHomotopy

/-! Physical arbitrary-length singleton tensor norm of the measured
ABA coefficients, using actual site Bargmann factorials and divided
derivatives. This is a positive norm and endpoint lower bound, not a
claim of the all-L Gaudin determinant formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.GeneralABA
open Complex Finset
open AdS5CFT4.SUSY.Singleton AdS5CFT4.SUSY.Singleton.IndexDifferential

def wordLabel {L m:ℕ}(s:Finset (Fin 4))(r:Occ L m):WordOcc (L+1):=
  fun j=>(colOcc (values r j),s)
def dividedFactor {L m:ℕ}(r:Occ L m):ℂ:=∏j,(values r j).factorial
def measuredWord {L m:ℕ}(s:Finset (Fin 4))(ψ:Occ L m→ℂ):WordFock (L+1):=
    ∑r:Occ L m,(ψ r/dividedFactor r) • wordBasis (L+1) (wordLabel s r)
def wordWeight {L:ℕ}(r:WordOcc L):ℝ:=∏j,gramWeight (r j)
def wordMeasuredNorm {L:ℕ}(v:WordFock L):ℝ:=
  ∑p∈((wordBasis L).repr v).support,wordWeight p*Complex.normSq ((wordBasis L).repr v p)

theorem wordLabel_injective {L m:ℕ}(s:Finset (Fin 4)):Function.Injective (wordLabel (L:=L) (m:=m) s):=by
  intro r t E
  apply values_injective L m
  funext j
  have H:=congrArg (fun q:WordOcc (L+1)=>(q j).1 (.inl (0:Fin 2))) E
  simpa [wordLabel,col_a] using H

theorem dividedFactor_ne {L m:ℕ}(r:Occ L m):dividedFactor r≠0:=by
  unfold dividedFactor
  exact prod_ne_zero_iff.mpr fun j _=>by exact_mod_cast Nat.factorial_ne_zero (values r j)

theorem wordWeight_divided {L m:ℕ}(s:Finset (Fin 4))(r:Occ L m):
    wordWeight (wordLabel s r)=Complex.normSq (dividedFactor r):=by
  unfold wordWeight dividedFactor
  rw [map_prod]
  exact prod_congr rfl fun j _=>by simp [wordLabel,col_weight,Complex.normSq_natCast,pow_two]

theorem wordCoord_measured {L m:ℕ}(s:Finset (Fin 4))(ψ:Occ L m→ℂ)(r:Occ L m):
    wordCoord (wordLabel s r) (measuredWord s ψ)=ψ r/dividedFactor r:=by
  unfold measuredWord
  simp_rw [map_sum,map_smul,wordCoord_basis,smul_eq_mul]
  rw [sum_eq_single r]
  · simp
  · intro t _ N
    rw [if_neg (fun E=>N (wordLabel_injective s E)),mul_zero]
  · simp

theorem measuredWord_support {L m:ℕ}(s:Finset (Fin 4))(ψ:Occ L m→ℂ):
    ((wordBasis (L+1)).repr (measuredWord s ψ)).support⊆univ.image (wordLabel (m:=m) s):=by
  intro p H
  by_contra N
  have E(r:Occ L m):wordLabel s r≠p:=fun Q=>N (mem_image.mpr ⟨r,mem_univ _,Q⟩)
  have Z:wordCoord p (measuredWord s ψ)=0:=by
    unfold measuredWord
    simp_rw [map_sum,map_smul,wordCoord_basis,smul_eq_mul]
    exact sum_eq_zero fun r _=>by rw [if_neg (E r),mul_zero]
  exact (Finsupp.mem_support_iff.mp H) Z

theorem actual_measured_word_norm {L m:ℕ}(s:Finset (Fin 4))(ψ:Occ L m→ℂ):
    wordMeasuredNorm (measuredWord s ψ)=∑r:Occ L m,Complex.normSq (ψ r):=by
  unfold wordMeasuredNorm
  rw [sum_subset (measuredWord_support s ψ)]
  · rw [sum_image (fun r _ t _ H=>wordLabel_injective s H)]
    apply sum_congr rfl
    intro r _
    change wordWeight (wordLabel s r)*Complex.normSq (wordCoord (wordLabel s r) (measuredWord s ψ))=_
    rw [wordCoord_measured,wordWeight_divided,Complex.normSq_div]
    field_simp [(Complex.normSq_pos.mpr (dividedFactor_ne r)).ne']
  · intro p _ H
    rw [Finsupp.notMem_support_iff.mp H,Complex.normSq_zero,mul_zero]

theorem endpoint_measured_bound(L:ℕ)(us:List ℝ)(s:Finset (Fin 4)):
    0<Complex.normSq (endpointFormula L us) ∧
    Complex.normSq (endpointFormula L us)≤wordMeasuredNorm (measuredWord s (abaState L us)):=by
  refine ⟨Complex.normSq_pos.mpr (endpointFormula_nonzero L us),?_⟩
  rw [actual_measured_word_norm,←actual_aba_endpoint]
  exact single_le_sum (f:=fun r:Occ L us.length=>Complex.normSq (abaState L us r))
    (fun _ _=>Complex.normSq_nonneg _) (mem_univ (endpointOcc L us.length))

theorem endpoint_normSq(L:ℕ)(us:List ℝ):
    Complex.normSq (endpointFormula L us)=
      (us.length.factorial:ℝ)^2*(us.map fun u:ℝ=>(u^2+1/4)^L).prod:=by
  have P:Complex.normSq ((us.map fun u:ℝ=>((u:ℂ)+I/2)^L).prod)=
      (us.map fun u:ℝ=>(u^2+1/4)^L).prod:=by
    induction us with
    | nil=>simp
    | cons u us IH=>
      simp only [List.map_cons,List.prod_cons,map_mul,map_pow,IH]
      congr 2
      rw [Complex.normSq_apply]
      simp [Complex.add_re,Complex.add_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
      ring
  unfold endpointFormula
  rw [map_mul,map_mul,map_pow,P]
  simp [Complex.normSq_natCast,pow_two]

#print axioms actual_measured_word_norm
#print axioms endpoint_measured_bound
#print axioms endpoint_normSq
end AdS5CFT4.Perturbative.SL2.GeneralABA
