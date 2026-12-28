import AdS5CFT4.Gauge.FreeMaxwellShear
import AdS5CFT4.Gauge.StressStructure

/-! # Complete separated-point Maxwell stress correlator directly from Wick

The two-form Green function is obtained by differentiating the photon
covariance, not from a conformal ansatz. Its two Wick pairings are evaluated
at arbitrary separation and all tensor indices. This proves the conformal
shape as well as its coefficient for the free photon, independently of the
curved-space anomaly and of a symmetry-based reconstruction.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FreeVector
open scoped BigOperators
open TT

private theorem s_eq (x : Point) : TT.sqr x = rSquare x := TT.sqr_sum x
private theorem delta_eq (i j : Space) : (Gauge.delta i j : ℝ) = TT.δ i j := by
  by_cases h : i=j <;> simp [Gauge.delta,TT.δ,h]

def photonAt (κ : ℝ) (x : Point) (i a k b : Space) :=
  (delta a b : ℝ)*(-part i (part k (G κ)) x)
def ffAt (κ : ℝ) (x : Point) (i a k b : Space) :=
  photonAt κ x i a k b - photonAt κ x i a b k - photonAt κ x a i k b + photonAt κ x a i b k

def exteriorReflection (x : Point) (i a k b : Space) :=
  reflection x i k*reflection x a b - reflection x i b*reflection x a k

theorem field_strength_two_form (κ : ℝ) {x : Point} (hx : x≠0) (i a k b : Space) :
    ffAt κ x i a k b = (4*κ/(TT.sqr x)^2)*exteriorReflection x i a k b := by
  have hs := (sqr_pos hx).ne'
  have hsr : rSquare x≠0 := s_eq x ▸ hs
  simp only [ffAt,photonAt,green_cross _ _ hsr,exteriorReflection,reflection,delta_eq,←s_eq]
  ring

private theorem row_orth {x : Point} (hx : x≠0) (a c : Space) :
    (∑ b : Space, reflection x a b*reflection x c b)=δ a c := by
  simp_rw [reflection_symm x a,reflection_symm x c]
  exact reflection_orthogonal hx a c

/-- The first of the two Wick cycles; the coefficient 2 is d−2 in four dimensions. -/
private theorem pair_contract {x : Point} (hx : x≠0) (i j k l : Space) :
    (∑ a : Space, ∑ b : Space, exteriorReflection x i a k b*exteriorReflection x j a l b) =
    2*reflection x i k*reflection x j l+δ i j*δ k l := by
  let R := reflection x
  have row (p q : Space) : (∑ b : Space, R p b*R q b)=δ p q := row_orth hx p q
  have col (p q : Space) : (∑ a : Space, R a p*R a q)=δ p q := reflection_orthogonal hx p q
  have inner (a : Space) :
      (∑ b : Space, exteriorReflection x i a k b*exteriorReflection x j a l b) =
      R i k*R j l - δ a j*(R i k*R a l) - δ i a*(R a k*R j l) + (R a k*R a l)*δ i j := by
    have term (b : Space) :
        exteriorReflection x i a k b*exteriorReflection x j a l b =
        (R a b*R a b)*(R i k*R j l) - (R a b*R j b)*(R i k*R a l) -
        (R i b*R a b)*(R a k*R j l)+(R i b*R j b)*(R a k*R a l) := by
      unfold exteriorReflection R; ring
    simp_rw [term]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,row]
    rw [show δ a a=1 by simp [δ]]
    ring
  change _ = 2*R i k*R j l+δ i j*δ k l
  simp_rw [inner]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,col]
  by_cases hij : i=j <;> by_cases hkl : k=l <;> simp [δ,ite_mul,hij,hkl] <;> ring

def pTwo (κ : ℝ) (x : Point) (i j k l : Space) :=
  ∑ a : Space, ∑ b : Space, (ffAt κ x i a k b*ffAt κ x j a l b+
    ffAt κ x i a l b*ffAt κ x j a k b)

/-- True connected Gaussian two-insertion trace-subtracted Maxwell stress. -/
def maxwellTwo (κ : ℝ) (x : Point) (i j k l : Space) :=
  pTwo κ x i j k l - δ i j/4*(∑ a : Space, pTwo κ x a a k l) -
  δ k l/4*(∑ a : Space, pTwo κ x i j a a) +
  δ i j*δ k l/16*(∑ a : Space, ∑ b : Space, pTwo κ x a a b b)

private def shapeP (x : Point) (i j k l : Space) :=
  2*(reflection x i k*reflection x j l+reflection x i l*reflection x j k)+2*δ i j*δ k l

private theorem wick_P (κ : ℝ) {x : Point} (hx : x≠0) (i j k l : Space) :
    pTwo κ x i j k l=(4*κ/(sqr x)^2)^2*shapeP x i j k l := by
  let f := 4*κ/(sqr x)^2
  have prod (a b : Space) (p q : Space) :
      ffAt κ x i a p b*ffAt κ x j a q b =
      f^2*(exteriorReflection x i a p b*exteriorReflection x j a q b) := by
    rw [field_strength_two_form _ hx,field_strength_two_form _ hx]; unfold f; ring
  simp only [pTwo,prod,Finset.sum_add_distrib,←Finset.mul_sum,pair_contract hx]
  rw [delta_symm l k]; unfold shapeP f; ring

private theorem shapeP_trace {x : Point} (hx : x≠0) (k l : Space) :
    (∑ a : Space, shapeP x a a k l)=12*δ k l := by
  have term (a : Space) : shapeP x a a k l =
      4*(reflection x a k*reflection x a l)+2*δ k l := by
    rw [shapeP,show δ a a=1 by simp [δ]]; ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,reflection_orthogonal hx]
  simp [Space]; ring

private theorem shapeP_ex (x : Point) (i j k l : Space) : shapeP x k l i j=shapeP x i j k l := by
  rw [shapeP,shapeP,reflection_symm x k i,reflection_symm x l j,reflection_symm x k j,
    reflection_symm x l i]; ring

theorem maxwell_tensor (κ : ℝ) {x : Point} (hx : x≠0) (i j k l : Space) :
    maxwellTwo κ x i j k l = (64*κ^2)*tensorTwo 4 x i j k l := by
  have p : (sqr x)^(-(4:ℝ)) = ((sqr x)^4)⁻¹ := by
    rw [Real.rpow_neg (sqr_pos hx).le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have diag : (∑ a : Space, δ a a) = 4 := by simp [δ,Space]
  have right (u v : Space) : (∑ a : Space, shapeP x u v a a)=12*δ u v := by
    simp_rw [shapeP_ex x _ _ u v]; exact shapeP_trace hx u v
  simp only [maxwellTwo,wick_P _ hx,←Finset.mul_sum,shapeP_trace hx,right,diag,tensorTwo,p]
  unfold shapeP shape
  field_simp [(sqr_pos hx).ne']; norm_num [Space] <;> ring

theorem normalized_maxwell_tensor {x : Point} (hx : x≠0) (i j k l : Space) :
    maxwellTwo (1/(4*Real.pi^2)) x i j k l = (4/Real.pi^4)*tensorTwo 4 x i j k l := by
  rw [maxwell_tensor _ hx]
  congr 1; ring

#print axioms normalized_maxwell_tensor
end AdS5CFT4.Gauge.FreeVector
