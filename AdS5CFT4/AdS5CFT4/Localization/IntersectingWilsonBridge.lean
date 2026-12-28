import AdS5CFT4.Localization.SphereBridgeStrongPointwise
/-! Giombi--Komatsu (arXiv:2003.04460) §3.2.1: a single
self-intersection has a reconnection into two ordinary nested
loops. At fixed sum of their cut areas the physical direction
changes only their separation d. We keep the same independent
N²-by-3 Gaussian coordinates even at degenerate face d=0.
The four-dimensional loop equation and its reconnection are
separate physical inputs. -/
noncomputable section
open MeasureTheory Finset Real
open scoped Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.IntersectingWilson
open SphereBridge AdS5CFT4.Protected.WickReal.Herm DGWGapGaussian

def faces(A h d:ℝ):Fin 3→ℝ:=![h-d/2,d,A-h-d/2]
def maxSeparate(A h:ℝ):ℝ:=2*min h (A-h)
lemma face_total(A h d:ℝ):totalArea (faces A h d)=A:=by
  simp [faces,totalArea,Fin.sum_univ_succ]
  ring
lemma cuts(A h d:ℝ):area (faces A h d) 1=h-d/2∧area (faces A h d) 2=h+d/2:=by
  simp [faces,area,mask,Fin.sum_univ_succ]
  ring
lemma available{A h d:ℝ}(D:0≤d)(E:d≤maxSeparate A h):
    ∀j,0≤faces A h d j:=by
  unfold maxSeparate at E
  have H:=min_le_left h (A-h)
  have K:=min_le_right h (A-h)
  intro j
  fin_cases j <;> simp [faces] <;> linarith
lemma upper{A h d:ℝ}(D:0≤d)(E:d≤maxSeparate A h)(j:Fin 3):
    faces A h d j≤A:=by
  have H:=single_le_sum (fun i _↦available D E i) (mem_univ j)
  exact H.trans_eq (face_total A h d)
lemma diag_cut_equal(N:ℕ)(A h g:ℝ)(z:ColourState N 3):
    matrixBridge g (faces A h 0) 1 z=matrixBridge g (faces A h 0) 2 z:=by
  have E:coeff (faces A h 0) 1=coeff (faces A h 0) 2:=by
    ext j
    have L:=cuts A h 0
    rw [coeff,coeff,L.1,L.2]
    fin_cases j <;> simp [faces,mask]
  simp only [matrixBridge,colourBridge,bridge,E]
lemma amplitude_bound{A h d:ℝ}(A0:0<A)(D:0≤d)(E:d≤maxSeparate A h)(N:ℕ)
    (g:ℝ){i:ℕ}(I:i≤3)(j:Fin 3):
    amplitude (N:=N) g 1 (faces A h d) i j≤sqrt N*|g|:=by
  let f:=faces A h d
  have X:0≤area f i:=by
    rw [←area_zero f]
    exact area_mono (available D E) (Nat.zero_le i)
  have Y:area f i≤A:=by
    rw [←face_total A h d,←area_last f]
    exact area_mono (available D E) I
  have B:area f i/A≤1:=(div_le_one A0).mpr Y
  have C:0≤area f i/A:=div_nonneg X A0.le
  have K:|mask i j-area f i/A|≤1:=by
    rw [abs_le]
    unfold mask
    split_ifs <;> constructor <;> linarith
  have T:|coeff f i j|≤sqrt A:=by
    rw [coeff,show totalArea f=A from face_total A h d,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    calc _≤sqrt (f j)*1:=mul_le_mul_of_nonneg_left K (sqrt_nonneg _)
         _≤sqrt A:=by rw [mul_one];exact sqrt_le_sqrt (upper D E j)
  unfold amplitude
  rw [abs_one,mul_one,face_total,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  calc _≤sqrt N*(|g|/sqrt A)*sqrt A:=mul_le_mul_of_nonneg_left T (by positivity)
       _=_:=by rw [mul_assoc,div_mul_cancel₀ _ (sqrt_pos.2 A0).ne']

@[fun_prop] theorem moving_matrix_cont{N:ℕ}(A h g:ℝ)(A0:A≠0)(i:ℕ)(z:ColourState N 3):
    Continuous (fun d:ℝ↦matrixBridge g (faces A h d) i z):=by
  apply continuous_matrix
  intro j k
  unfold matrixBridge material colourBridge bridge lin coeff
  simp_rw [face_total]
  split_ifs <;> unfold area faces <;> fun_prop

def pair(N:ℕ)(A h g d:ℝ):ℝ:=
    (∫z:ColourState N 3,wilsonPairReal g 1 1 (faces A h d) 1 2 z ∂colourMeasure N 3)/(N:ℝ)^2
theorem pair_pos(N:ℕ)[NeZero N](A h g d:ℝ):0<pair N A h g d:=by
  have N0:(0:ℝ)<N:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply div_pos _ (sq_pos_of_pos N0)
  rw [integral_pos_iff_support_of_nonneg (fun z↦(wilson_pair_pos g 1 1 (faces A h d) 1 2 z).le)
    (wilson_pair_i g 1 1 (faces A h d) 1 2)]
  have E:Function.support (wilsonPairReal (N:=N) g 1 1 (faces A h d) 1 2)=Set.univ:=by
    ext z
    simp [(wilson_pair_pos g 1 1 (faces A h d) 1 2 z).ne']
  rw [E]
  unfold colourMeasure gaussianCartan
  simp
#print axioms amplitude_bound
#print axioms pair_pos
end AdS5CFT4.Localization.IntersectingWilson
