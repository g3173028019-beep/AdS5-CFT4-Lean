import AdS5CFT4.Localization.ClassicalMagneticMeasure
/-! Root factors for the B/C/D massless localized circular lines.
Keep the factor 2^N for the C root product until the genuine
normalized ratio, rather than conflating B and C root lengths. -/
open Real Finset MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic
open SelectedMagnetic SelectedHermiteIntegral
inductive Family where
  | B | C | D
deriving DecidableEq

def mode:Family→ℕ
  | .B | .C =>1
  | .D =>0
def dual:Family→Family
  | .B =>.C
  | .C =>.B
  | .D =>.D
def factor(f:Family)(N:ℕ):ℝ:=
  if f=.C then 2^N else 1
def physicalRoot{N:ℕ}(f:Family)(a:Fin N→ℂ):ℂ:=
  match f with
  | .B => pairC a*(∏i,a i)
  | .C => pairC a*(∏i,2*a i)
  | .D => pairC a
lemma mode_le(f:Family):mode f≤1:=by cases f <;> decide
lemma mode_dual(f:Family):mode (dual f)=mode f:=by cases f <;>rfl
lemma factor_pos(f:Family)(N:ℕ):0<factor f N:=by unfold factor;split <;>positivity
lemma root_factor{N:ℕ}(f:Family)(a:Fin N→ℂ):
    physicalRoot f a=(factor f N:ℂ)*rootCplx (mode f) a:=by
  cases f
  · simp [physicalRoot,factor,mode,rootCplx];ring
  · simpa [physicalRoot,factor,mode] using C_factor a
  · simp [physicalRoot,factor,mode,rootCplx]
theorem original_shift{N:ℕ}(f:Family)(B:cartan N)(z:ℂ)(x:cartan N):
    physicalRoot f (fun i↦(x i:ℂ)+z*(B i:ℂ))=
      (factor f N:ℂ)*A (ν (mode f) N) B z x:=by
  rw [root_factor]
  unfold ν
  rw [shifted_root _ (mode_le f)]
def actualWeight{N:ℕ}(f:Family)(x:cartan N):ℝ:=
  Complex.normSq (physicalRoot f (fun i↦(x i:ℂ)))
theorem weight_factor{N:ℕ}(f:Family)(x:cartan N):
    actualWeight f x=(factor f N)^2*weight (ν (mode f) N) x:=by
  unfold actualWeight
  have P:=original_shift f (0:cartan N) (0:ℂ) x
  simp only [zero_mul,add_zero] at P
  rw [P,map_mul,Complex.normSq_ofReal]
  have H:=real_A (mode f) (mode_le f) (0:cartan N) 0 x
  simp only [zero_mul,add_zero,Complex.ofReal_zero] at H
  rw [H,Complex.normSq_ofReal,weight,pow_two,pow_two]
  rfl
def partition(f:Family)(N:ℕ):ℝ:=∫x:cartan N,actualWeight f x ∂gaussianCartan N
lemma partition_eq(f:Family)(N:ℕ):
    partition f N=(factor f N)^2*part (ν (mode f) N):=by
  unfold partition part sourceI sourceW
  simp_rw [weight_factor,Pi.zero_apply,zero_mul,Real.exp_zero,prod_const_one,mul_one]
  rw [integral_const_mul]
theorem partition_pos(f:Family)(N:ℕ):0<partition f N:=by
  rw [partition_eq]
  exact mul_pos (sq_pos_of_pos (factor_pos f N)) (part_positive _ (occupation_injective _ _))
def originalRho{N:ℕ}(f:Family)(B:cartan N)(z:ℂ)(x:cartan N):ℝ:=
  exp ((∑i,(z.im*B i)^2/2)+(∑i,h B z i*x i))*
    Complex.normSq (physicalRoot f (fun i↦(x i:ℂ)+((z.im:ℂ)*Complex.I)*(B i:ℂ)))
lemma originalRho_eq{N:ℕ}(f:Family)(B:cartan N)(z:ℂ)(x:cartan N):
    originalRho f B z x=(factor f N)^2*rho (mode f) B z x:=by
  rw [originalRho,original_shift,map_mul,Complex.normSq_ofReal,rho,pow_two]
  ring
def magnet{N:ℕ}(f:Family)(B:cartan N)(z:ℂ):ℝ:=
  (∫x,originalRho f B z x ∂gaussianCartan N)/partition f N
def electric{N:ℕ}(f:Family)(v:cartan N):ℝ:=
  (∫x,actualWeight f x*∏i,exp (v i*x i) ∂gaussianCartan N)/partition f N
theorem original_integrable{N:ℕ}(f:Family)(B:cartan N)(z:ℂ):
    Integrable (originalRho f B z) (gaussianCartan N):=by
  rw [show originalRho f B z=(fun x↦(factor f N)^2*rho (mode f) B z x) by
    funext x;exact originalRho_eq f B z x]
  exact (raw_integrable _ (mode_le f) B z).const_mul _
theorem magnet_eq{N:ℕ}(f:Family)(B:cartan N)(z:ℂ):
    magnet f B z=raw (mode f) B z/part (ν (mode f) N):=by
  unfold magnet raw
  simp_rw [originalRho_eq]
  rw [integral_const_mul,partition_eq]
  field_simp [(factor_pos f N).ne',(part_positive _ (occupation_injective _ _)).ne']
theorem electric_eq{N:ℕ}(f:Family)(v:cartan N):
    electric f v=sourceI (ν (mode f) N) v/part (ν (mode f) N):=by
  unfold electric sourceI sourceW
  simp_rw [weight_factor,mul_assoc]
  rw [integral_const_mul,partition_eq]
  field_simp [(factor_pos f N).ne',(part_positive _ (occupation_injective _ _)).ne']
theorem true_sector{N:ℕ}(f:Family)(B:cartan N)(z:ℂ):
    magnet f B z=electric (dual f) (fun i↦‖z‖*B i):=by
  rw [magnet_eq,measured _ (mode_le f),electric_eq,mode_dual]
#print axioms partition_pos
#print axioms original_integrable
#print axioms true_sector
end AdS5CFT4.Localization.ClassicalMagnetic
