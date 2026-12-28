import AdS5CFT4.Protected.ContactFrame
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Full position-space Witten 3-point in any boundary dimension
A real (n+1)-dimensional inversion in the bulk moves a leg to infinity, with
absolute Jacobian |Z-a|^(-2(n+1)) cancelling the hyperbolic volume change.
The boundary points are arbitrary, not confined to a specially chosen plane. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact
open Real MeasureTheory Set Filter
open scoped Topology
variable {n : ℕ}
section BulkInversion
open EuclideanGeometry
abbrev Ambient (n : ℕ) := WithLp 2 (Point n)
def flat (x : (E n)) : (Ambient n) := WithLp.toLp 2 (0,x)
def upper {n : ℕ} : Set (Ambient n) := {Z|0<Z.fst}
def invBulk (c : (E n)) : (Ambient n)→(Ambient n) := inversion (flat c) 1
def invBdy (c : (E n)) : (E n)→(E n) := inversion c 1

lemma integral_upper (F : (Ambient n)→ℝ) :
    (∫ Z:(Point n),F (WithLp.toLp 2 Z) ∂(halfSpace n))=∫ Z in upper,F Z := by
  have hh: (WithLp.toLp 2 : (Point n)→(Ambient n)) ⁻¹' upper=Ioi 0 ×ˢ (univ : Set (E n)) := by ext Z;simp [upper]
  have q:=(WithLp.volume_preserving_toLp ℝ (E n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Point n)).measurableEmbedding F upper
  rw [hh] at q;unfold halfSpace rayMeasure;rw [Measure.restrict_prod_eq_prod_univ];exact q

lemma flat_dist_sq (Z : (Ambient n)) (x : (E n)) :
    dist Z (flat x)^2=Z.fst^2+dist Z.snd x^2 := by
  simp only [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,WithLp.sub_snd]
  change ‖Z.fst-0‖^2+‖Z.snd-x‖^2=_
  rw [sub_zero,Real.norm_eq_abs,sq_abs]

lemma boundary_distance (x y : (E n)) : dist (flat x) (flat y)=dist x y := by
  have h:=flat_dist_sq (flat x) y
  change _=(0:ℝ)^2+dist x y^2 at h
  nlinarith [sq_nonneg (dist (flat x) (flat y)-dist x y),dist_nonneg (x:=flat x) (y:=flat y),dist_nonneg (x:=x) (y:=y)]

lemma fst_inverse (c : (E n)) (Z : (Ambient n)) :
    (invBulk c Z).fst=(1/dist Z (flat c))^2*Z.fst := by
  change (1/dist Z (flat c))^2*(Z.fst-0)+0=_;ring

lemma inverse_flat (c x : (E n)) : invBulk c (flat x)=flat (invBdy c x) := by
  apply (WithLp.ofLp_injective 2);apply Prod.ext
  · change (invBulk c (flat x)).fst=0;rw [fst_inverse];change _=(0:ℝ);simp [flat]
  · change (1/dist (flat x) (flat c))^2 • (x-c)+c=(1/dist x c)^2 • (x-c)+c
    rw [boundary_distance]

lemma away {Z : (Ambient n)} (hz : Z∈upper) (c : (E n)) : Z≠flat c := by
  rintro rfl;exact (lt_irrefl (0:ℝ)) hz

lemma inv_upper {Z : (Ambient n)} (hz : Z∈upper) (c : (E n)) : invBulk c Z∈upper := by
  change 0<(invBulk c Z).fst;rw [fst_inverse]
  have hd := dist_pos.mpr (away hz c);exact mul_pos (by positivity) hz

lemma invert_image (c : (E n)) : invBulk c '' upper = upper := by
  ext Z;constructor
  · rintro ⟨u,hu,rfl⟩;exact inv_upper hu c
  · intro hz;exact ⟨invBulk c Z,inv_upper hz c,inversion_involutive _ one_ne_zero _⟩

lemma upper_measurable : MeasurableSet (upper (n:=n)) := measurableSet_lt measurable_const (show Continuous (fun Z : (Ambient n)=>Z.fst) by fun_prop).measurable

lemma ambient_rank : Module.finrank ℝ (Ambient n)=n+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Point n)).finrank_eq];simp [Point,E,Module.finrank_prod, Nat.add_comm]

lemma inversion_jacobian (c : (E n)) (Z : (Ambient n)) : |(fderiv ℝ (invBulk c) Z).det|=1/(dist Z (flat c))^(2*(n+1)) := by
  rw [invBulk,fderiv_inversion]
  let U:Submodule ℝ (Ambient n):=(ℝ ∙ (Z-flat c))ᗮ
  change |LinearMap.det (((1:ℝ)/dist Z (flat c))^2 • U.reflection.toLinearMap)|=_
  simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    ambient_rank,←pow_mul,one_div,inv_pow]
  exact abs_of_nonneg (by positivity)

lemma invert_integral (c : (E n)) (F : (Ambient n)→ℝ) :
    (∫ Z in upper,F Z)=∫ Z in upper,(1/dist Z (flat c)^(2*(n+1)))*F (invBulk c Z) := by
  have h:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=upper) (f:=invBulk c)
    (f':=fun Z=>fderiv ℝ (invBulk c) Z) upper_measurable
    (fun Z hz=>(hasFDerivAt_inversion (c:=flat c) (R:=1) (x:=Z) (away hz c)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective (flat c) one_ne_zero).injOn F
  simpa only [invert_image,inversion_jacobian,smul_eq_mul] using h
end BulkInversion


section ThreeFinite
open EuclideanGeometry

def leg (δ : ℝ) (x : (E n)) (Z : (Ambient n)) := (Z.fst/dist Z (flat x)^2)^δ
def inverseVolume (Z : (Ambient n)) := Z.fst^(-((n:ℝ)+1))
def pairInFrame (d : Data n) (x y : (E n)) (Z : (Ambient n)) := inverseVolume Z*leg d.a x Z*leg d.b y Z*Z.fst^d.c
def threeAtFinite (d : Data n) (x y w : (E n)) (Z : (Ambient n)) := inverseVolume Z*leg d.a x Z*leg d.b y Z*leg d.c w Z

lemma leg_realized (δ : ℝ) (x : (E n)) {Z : (Ambient n)} (hz : Z∈upper) :
    leg δ x Z=Kraw δ Z.fst Z.snd x := by
  change 0<Z.fst at hz
  rw [scalarBulkKernel_formula δ hz,leg,flat_dist_sq,add_comm]

lemma coord_transport (f : (Point n)→ℝ) (F : (Ambient n)→ℝ) (h : ∀ Z∈upper,f Z.ofLp=F Z) :
    (∫ P,f P ∂(halfSpace n))=∫ Z in upper,F Z := by
  rw [←integral_upper]
  apply integral_congr_ae
  have hz : ∀ᵐ P : (Point n) ∂(halfSpace n),0<P.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  filter_upwards [hz] with P hP;exact h (WithLp.toLp 2 P) hP

lemma inverse_dist {Z : (Ambient n)} (hz : Z∈upper) {a c : (E n)} (ha : a≠c) :
    dist (invBulk c Z) (flat a) =
    dist a c/dist Z (flat c)*dist Z (flat (invBdy c a)) := by
  have hac : flat a≠flat c := fun h=>ha (congrArg WithLp.snd h)
  have haa : invBulk c (flat a)≠flat c := fun h=>hac ((inversion_eq_center one_ne_zero).mp h)
  have q:=dist_inversion_inversion (away hz c) haa (1:ℝ)
  change dist (invBulk c Z) (invBulk c (invBulk c (flat a))) =
      1^2/(dist Z (flat c)*dist (invBulk c (flat a)) (flat c))*dist Z (invBulk c (flat a)) at q
  rw [show invBulk c (invBulk c (flat a))=flat a from inversion_involutive _ one_ne_zero _,
    show dist (invBulk c (flat a)) (flat c)=1^2/dist (flat a) (flat c) from dist_inversion_center ..,
    boundary_distance,inverse_flat,one_pow] at q
  rw [q];field_simp [(dist_pos.mpr (away hz c)).ne',(dist_pos.mpr ha).ne']

lemma other_inverse_leg (δ : ℝ) {Z : (Ambient n)} (hz : Z∈upper) {a c : (E n)} (ha : a≠c) :
    leg δ a (invBulk c Z)=(dist a c)^(-2*δ)*leg δ (invBdy c a) Z := by
  have hA:=dist_pos.mpr ha
  have hD:=dist_pos.mpr (away hz c)
  have hU:=dist_pos.mpr (away hz (invBdy c a))
  have h : (invBulk c Z).fst / dist (invBulk c Z) (flat a)^2 =
      (Z.fst/dist Z (flat (invBdy c a))^2)/(dist a c)^2 := by
    rw [fst_inverse,inverse_dist hz ha];field_simp <;> ring
  have hc : ((dist a c)^2)^δ=(dist a c)^(2*δ) := by rw [←rpow_two,←rpow_mul hA.le]
  change 0<Z.fst at hz
  unfold leg;rw [h,div_rpow (div_nonneg (le_of_lt hz) (sq_nonneg _)) (sq_nonneg _),hc,
    show (-2:ℝ)*δ=-(2*δ) by ring,rpow_neg hA.le];ring

lemma center_leg (δ : ℝ) {Z : (Ambient n)} (hz : Z∈upper) (c : (E n)) :
    leg δ c (invBulk c Z)=Z.fst^δ := by
  unfold leg;rw [fst_inverse,show dist (invBulk c Z) (flat c)=1^2/dist Z (flat c) from dist_inversion_center ..]
  congr 1;field_simp [(dist_pos.mpr (away hz c)).ne']

lemma volume_inverse {Z : (Ambient n)} (hz : Z∈upper) (c : (E n)) :
    (1/dist Z (flat c)^(2*(n+1)))*inverseVolume (invBulk c Z)=inverseVolume Z := by
  have hi:=inv_upper hz c
  change 0<(invBulk c Z).fst at hi
  change 0<Z.fst at hz
  have hd := (dist_pos.mpr (away hz c)).ne'
  unfold inverseVolume
  rw [←Nat.cast_add_one, rpow_neg hi.le,rpow_natCast,rpow_neg (le_of_lt hz),rpow_natCast,fst_inverse,
    mul_pow,←pow_mul]
  simp only [one_div, inv_pow, mul_inv_rev, inv_inv]
  field_simp [hd, ne_of_gt hz]

def fullDensity (d : Data n) (x y w : (E n)) (Z : (Point n)) :=
  Z.1^(-((n:ℝ)+1))*Kraw d.a Z.1 Z.2 x*Kraw d.b Z.1 Z.2 y*Kraw d.c Z.1 Z.2 w
def fullIntegral (d : Data n) (x y w : (E n)) := ∫ Z,fullDensity d x y w Z ∂(halfSpace n)

lemma move_to_infinity (d : Data n) {x y w : (E n)} (hx : x≠w) (hy : y≠w) :
    fullIntegral d x y w=(dist x w)^(-2*d.a)*(dist y w)^(-2*d.b)*
      frameIntegral d (invBdy w x) (invBdy w y) := by
  have hthree : fullIntegral d x y w=∫ Z in upper,threeAtFinite d x y w Z :=
    coord_transport _ _ (fun Z hZ=>by simp only [fullDensity,threeAtFinite,inverseVolume,leg_realized _ _ hZ];rfl)
  have htwo : frameIntegral d (invBdy w x) (invBdy w y)=
      ∫ Z in upper,pairInFrame d (invBdy w x) (invBdy w y) Z :=
    coord_transport _ _ (fun Z hZ=>by simp only [frameDensity,pairInFrame,inverseVolume,leg_realized _ _ hZ];rfl)
  rw [hthree,invert_integral w,htwo,←integral_const_mul]
  apply setIntegral_congr_fun upper_measurable;intro Z hz
  change _*((inverseVolume _*leg _ _ _*leg _ _ _)*leg _ _ _)=_*(inverseVolume _*leg _ _ _*leg _ _ _*_)
  rw [other_inverse_leg d.a hz hx,other_inverse_leg d.b hz hy,center_leg d.c hz]
  linear_combination (dist x w)^(-2*d.a) * (dist y w)^(-2*d.b) * leg d.a (invBdy w x) Z *
    leg d.b (invBdy w y) Z * Z.fst^d.c * volume_inverse hz w

lemma distance_scale (d : Data n) {X Y D : ℝ} (hx : 0<X) (hy : 0<Y) (hD : 0<D) :
    X^(-2*d.a)*Y^(-2*d.b)*(D/(X*Y))^(-2*d.p)=
      D^(-2*d.p)*Y^(-2*d.q)*X^(-2*d.r) := by
  rw [div_rpow hD.le (by positivity),mul_rpow hx.le hy.le,div_eq_mul_inv,mul_inv_rev,
    ←rpow_neg hx.le,←rpow_neg hy.le]
  have ax : X^(-2*d.a)*X^(-(-2*d.p))=X^(-2*d.r) := by rw [←rpow_add hx];congr 1;unfold Data.a;ring
  have byy : Y^(-2*d.b)*Y^(-(-2*d.p))=Y^(-2*d.q) := by rw [←rpow_add hy];congr 1;unfold Data.b;ring
  rw [←ax,←byy];ring

/-- Full finite-position three-point Witten diagram with no boundary point at infinity.
The proof uses the honest four-dimensional inversion Jacobian on the upper half-space. -/
theorem contact_three (d : Data n) {x y w : (E n)} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    fullIntegral d x y w=contactCoefficient d*
      ((dist x y)^(-2*d.p)*(dist y w)^(-2*d.q)*(dist x w)^(-2*d.r)) := by
  have hi : invBdy w x≠invBdy w y := fun h=>hxy (inversion_injective w one_ne_zero h)
  have hd:=dist_inversion_inversion hxw hyw (1:ℝ)
  change dist (invBdy w x) (invBdy w y)=_ at hd
  rw [one_pow,one_div,←div_eq_inv_mul] at hd
  rw [move_to_infinity d hxw hyw,contact_at_infinity d hi,hd,
    ←distance_scale d (dist_pos.mpr hxw) (dist_pos.mpr hyw) (dist_pos.mpr hxy)];ring
end ThreeFinite


theorem full_integrable (d : Data n) {x y w : (E n)} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    Integrable (fullDensity d x y w) (halfSpace n) := by
  apply Integrable.of_integral_ne_zero
  change fullIntegral d x y w≠0
  rw [move_to_infinity d hxw hyw]
  have hi : invBdy w x≠invBdy w y :=
    fun h=>hxy (EuclideanGeometry.inversion_injective w one_ne_zero h)
  have h0 := frame_equation d hi
  have h1:=mul_pos (frameScale_pos d (dist_pos.mpr hi)) (beta_pos d.hq d.hr)
  have h2 : frameIntegral d (invBdy w x) (invBdy w y)≠0 := by
    intro h;rw [h,mul_zero] at h0;linarith
  exact mul_ne_zero (mul_ne_zero (rpow_pos_of_pos (dist_pos.mpr hxw) _).ne'
    (rpow_pos_of_pos (dist_pos.mpr hyw) _).ne') h2


end AdS5CFT4.Protected.Witten.Contact
#print axioms AdS5CFT4.Protected.Witten.Contact.contact_three
#print axioms AdS5CFT4.Protected.Witten.Contact.full_integrable
