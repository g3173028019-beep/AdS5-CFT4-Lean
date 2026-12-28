import AdS5CFT4.Localization.SphereBridgeTracelessProjector
/-! # Actual trace-free Wilson exponent and the centre-source shift
The ordinary U(N) matrix exponential is multiplied by a real
scalar factor when removing its trace. Translating the original
Gaussian colour increments precisely along the centre dual vector
therefore shifts each actual matrix by a scalar identity.
-/
noncomputable section
open Matrix Finset
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def meanTrace{N:ℕ}(M:MatN N):ℝ:=(Matrix.trace M).re/(N:ℝ)
def tracelessMatrix{N:ℕ}(M:MatN N):MatN N:=M+algebraMap ℂ (MatN N) ((-meanTrace M:ℝ):ℂ)
theorem trace_real{N:ℕ}(M:MatN N)(H:M.IsHermitian):Matrix.trace M=((Matrix.trace M).re:ℂ):=by
  rw [H.trace_eq_sum_eigenvalues,Complex.re_sum]
  push_cast
  exact sum_congr rfl (fun _ _↦rfl)
theorem real_traceless{N:ℕ}[NeZero N](M:MatN N)(H:M.IsHermitian):Matrix.trace (tracelessMatrix M)=0:=by
  unfold tracelessMatrix meanTrace
  rw [Algebra.algebraMap_eq_smul_one,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin,
    trace_real M H,Complex.ofReal_re,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_natCast]
  have J:(N:ℂ)≠0:=by exact_mod_cast (NeZero.ne N)
  field_simp <;> ring
theorem scalar_shift_wilson{N:ℕ}(M:MatN N)(h:ℝ):
    matrixWilson (M+algebraMap ℂ (MatN N) (h:ℂ))=(Real.exp h:ℂ)*matrixWilson M:=by
  unfold matrixWilson
  let c:MatN N:=algebraMap ℂ (MatN N) (h:ℂ)
  have EC:Commute M c:=(Algebra.commutes ((h:ℂ)) M).symm
  have E:NormedSpace.exp (M+c)=NormedSpace.exp M*NormedSpace.exp c:=NormedSpace.exp_add_of_commute EC
  change Matrix.trace (NormedSpace.exp (M+c))=_
  rw [E]
  have F:NormedSpace.exp c=algebraMap ℂ (MatN N) (Complex.exp (h:ℂ)):=by
    unfold c
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm (𝕂:=ℂ) (𝔸:=MatN N) (h:ℂ)).symm
  rw [F,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one,Matrix.trace_smul,smul_eq_mul,
    ←Complex.ofReal_exp]
theorem free_wilson_factor{N:ℕ}(M:MatN N):
    (matrixWilson (tracelessMatrix M)).re=Real.exp (-meanTrace M)*(matrixWilson M).re:=by
  rw [tracelessMatrix,scalar_shift_wilson,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
def centreDual{N m:ℕ}(a b:Fin m→ℝ):ColourState N m:=dualColour a b (centerCoord N) (centerCoord N)
theorem centre_dual_norm{N m:ℕ}[NeZero N](a b:Fin m→ℝ):
    colourSq (centreDual (N:=N) a b)=(coefSq a+coefSq b+2*coefCross a b)/(N:ℝ):=by
  unfold centreDual;rw [dual_norm_sq,center_square];ring
theorem center_mean_read{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    meanTrace (sourceMatrix g t d i z)=realDot (actualCoordinate g t d i z) (centerCoord N):=by
  rw [center_dot_trace,source_real_material,meanTrace];ring
theorem centre_dual_mean{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    meanTrace (sourceMatrix g t d i z)+meanTrace (sourceMatrix g s d k z)=
      colourDot (centreDual (actualCoeff g t d i) (actualCoeff g s d k)) z:=by
  rw [center_mean_read,center_mean_read];exact dual_pair_read ..
theorem material_scale{N:ℕ}(r:ℝ)(u:Edge N→ℝ):
    material (r•u)=(r:ℂ)•material u:=by
  ext i j
  rw [Matrix.smul_apply]
  unfold material
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  split_ifs <;> ring
theorem actual_coordinate_sub{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z h:ColourState N m):
    actualCoordinate g t d i (z-h)=actualCoordinate g t d i z-actualCoordinate g t d i h:=by
  funext e
  simp [actualCoordinate,Pi.sub_apply,mul_sub,sum_sub_distrib]
theorem source_sub{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z h:ColourState N m):
    sourceMatrix g t d i (z-h)=sourceMatrix g t d i z-sourceMatrix g t d i h:=by
  simp only [source_real_material,actual_coordinate_sub,material_sub]
theorem coord_center_left{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(b:Fin m→ℝ):
    actualCoordinate g t d i (centreDual (N:=N) (actualCoeff g t d i) b)=
      (coefSq (actualCoeff g t d i)+coefCross (actualCoeff g t d i) b)•centerCoord N:=by
  funext e
  unfold actualCoordinate centreDual dualColour coefSq coefCross
  simp only [Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc,sum_add_distrib,add_mul]
  simp_rw [←mul_assoc,←sum_mul,pow_two]
theorem center_dual_comm{N m:ℕ}(a b:Fin m→ℝ):
    centreDual (N:=N) a b=centreDual b a:=by funext e j;unfold centreDual dualColour;ring
theorem coef_cross_comm{m:ℕ}(a b:Fin m→ℝ):coefCross a b=coefCross b a:=by unfold coefCross;apply sum_congr rfl;intro j _;ring
def shiftLeft{m:ℕ}(a b:Fin m→ℝ)(N:ℕ):ℝ:=(coefSq a+coefCross a b)/(N:ℝ)
theorem source_center_left{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(b:Fin m→ℝ):
    sourceMatrix g t d i (centreDual (N:=N) (actualCoeff g t d i) b)=
      algebraMap ℂ (MatN N) (shiftLeft (actualCoeff g t d i) b N:ℂ):=by
  rw [source_real_material,coord_center_left,material_scale,center_material,Algebra.algebraMap_eq_smul_one,
    smul_smul,shiftLeft,Complex.ofReal_div,Complex.ofReal_natCast,div_eq_mul_inv]
theorem source_shift_left{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(b:Fin m→ℝ)(z:ColourState N m):
    sourceMatrix g t d i (z-centreDual (actualCoeff g t d i) b)=sourceMatrix g t d i z+
      algebraMap ℂ (MatN N) ((-shiftLeft (actualCoeff g t d i) b N:ℝ):ℂ):=by
  rw [source_sub,source_center_left,Complex.ofReal_neg,map_neg,sub_eq_add_neg]
theorem source_shift_right{N m:ℕ}(g s:ℝ)(d:Fin m→ℝ)(k:ℕ)(a:Fin m→ℝ)(z:ColourState N m):
    sourceMatrix g s d k (z-centreDual a (actualCoeff g s d k))=sourceMatrix g s d k z+
      algebraMap ℂ (MatN N) ((-shiftLeft (actualCoeff g s d k) a N:ℝ):ℂ):=by
  simpa only [center_dual_comm (N:=N) a (actualCoeff g s d k)] using
    source_shift_left g s d k a z
#print axioms real_traceless
#print axioms free_wilson_factor
#print axioms source_shift_left
#print axioms source_shift_right
end AdS5CFT4.Localization.SphereBridge
