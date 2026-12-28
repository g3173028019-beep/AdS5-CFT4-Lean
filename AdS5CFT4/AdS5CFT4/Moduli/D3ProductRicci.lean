import AdS5CFT4.Moduli.D3QuadricCurvature

/-! Ricci trace in the induced metric, computed without choosing a
coordinate singularity or presuming the Ricci signs. A projected
pseudo-orthonormal *ambient* frame resolves the inverse tangent metric.
The missing normal removes exactly one dimension. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB
open Matrix Real
open scoped BigOperators
variable {n:ℕ} (S:V n)
def evec (i:Fin n) : V n := fun j↦if j=i then 1 else 0
theorem eval_g (i:Fin n) (v:V n) : g S (evec i) v=S i*v i := by
  simp [g,evec,ite_mul,mul_ite]

theorem projected_dots {c:ℝ} (hc:c≠0) {p u:V n} (pp:g S p p=c) (up:g S p u=0) (i:Fin n) :
    g S (proj S c p (evec i)) u=S i*u i ∧
    g S (proj S c p (evec i)) (proj S c p (evec i))=
       S i-(S i*p i)^2/c := by
  have e:=eval_g S i p
  constructor
  · simp [proj,up,eval_g]
  · simp only [proj,g_sub_l,g_smul_l,g_sub,g_smul,pp,g_symm S p (evec i),eval_g,evec,if_pos rfl]
    field_simp <;> ring <;> simp

theorem projected_completeness {c:ℝ} (hc:c≠0) (sgn:∀i,S i^2=1) {p u v:V n} (pp:g S p p=c)
    (ut:g S p u=0) (vt:g S p v=0) :
    ∑i,S i*(g S (proj S c p (evec i)) u*g S (proj S c p (evec i)) v)=g S u v := by
  unfold g
  apply Finset.sum_congr rfl; intro i _
  change S i*(g S (proj S c p (evec i)) u*g S (proj S c p (evec i)) v)=_
  rw [(projected_dots S hc pp ut i).1,(projected_dots S hc pp vt i).1]
  linear_combination (norm:=ring_nf) S i*u i*v i*sgn i

theorem dimension_trace {c:ℝ} (hc:c≠0) (sgn:∀i,S i^2=1) {p:V n} (pp:g S p p=c) :
    ∑i,S i*g S (proj S c p (evec i)) (proj S c p (evec i))=(n:ℝ)-1 := by
  have term (i:Fin n) : S i*g S (proj S c p (evec i)) (proj S c p (evec i))=
      1-S i*(p i*p i)/c := by
    have tz : g S p (0:V n)=0 := by simp [g]
    rw [(projected_dots S hc pp tz i).2]
    field_simp; linear_combination (norm:=ring_nf) (c-S i*p i^2)*sgn i
  simp only [term,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ←Finset.sum_div]
  change (n:ℝ)-g S p p/c=_; rw [pp,div_self hc]

def shapeR (c:ℝ) (x y z:V n) := (g S y z/c) • x-(g S x z/c) • y
def quadricRicci (c:ℝ) (p y z:V n) :=
  ∑i,S i*g S (proj S c p (evec i)) (shapeR S c (proj S c p (evec i)) y z)

theorem gauss_trace {c:ℝ} (hc:c≠0) (sgn:∀i,S i^2=1) {p u v:V n} (pp:g S p p=c)
    (tu:g S p u=0) (tv:g S p v=0) : quadricRicci S c p u v=((n:ℝ)-2)/c*g S u v := by
  have e : quadricRicci S c p u v =
      (g S u v/c)*(∑i,S i*g S (proj S c p (evec i)) (proj S c p (evec i))) -
      (∑i,S i*(g S (proj S c p (evec i)) u*g S (proj S c p (evec i)) v))/c := by
    rw [quadricRicci,Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [shapeR,g_sub,g_smul]; ring
  rw [e,dimension_trace S hc sgn pp,projected_completeness S hc sgn pp tu tv]; ring

def adsSign : V 6 := ![-1,1,-1,1,1,1]
def sphereSign : V 6 := fun _↦1
open AdS5CFT4.Perturbative.Penrose
def ambientCoords (a:Amb) : V 6 :=
  ![(a.P+a.Q)/2,(a.P-a.Q)/2,a.X 0,a.X 1,a.X 2,a.X 3]
theorem ads_form (a b:Amb) : g adsSign (ambientCoords a) (ambientCoords b)=amb a b := by
  simp [g,adsSign,ambientCoords,amb,minkowski4,Fin.sum_univ_succ]; ring

theorem sphere_form (u v:D3Transverse) :
    g sphereSign (fun i↦u i) (fun i↦v i)=inner ℝ u v := by
  rw [PiLp.inner_apply]; simp [g,sphereSign,Real.inner_apply,mul_comm]

/-- Independently traced AdS and sphere blocks; their metric squares
are L² times the corresponding normalized ambient bilinear form. -/
theorem two_factors {a:Amb} (ha:amb a a= -1) (x y:Amb) (hx:amb a x=0) (hy:amb a y=0)
    (ω:FiveSphere) (u v:D3Transverse) (hu:sphereTangent ω u) (hv:sphereTangent ω v) {L:ℝ} (hL:0<L) :
    quadricRicci adsSign (-1) (ambientCoords a) (ambientCoords x) (ambientCoords y)=
      (-4/L^2)*(L^2*amb x y) ∧
    quadricRicci sphereSign 1 (fun i↦(ω:D3Transverse) i) (fun i↦u i) (fun i↦v i)=
      (4/L^2)*(L^2*inner ℝ u v) := by
  have pp : g sphereSign (fun i↦(ω:D3Transverse) i) (fun i↦(ω:D3Transverse) i)=1 := by
    rw [sphere_form,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  constructor
  · rw [gauss_trace adsSign (by norm_num) (fun i↦by fin_cases i <;> norm_num [adsSign])
        (by simpa [ads_form] using ha) (by simpa [ads_form] using hx) (by simpa [ads_form] using hy),ads_form]
    norm_num; field_simp
  · rw [gauss_trace sphereSign one_ne_zero (by simp [sphereSign]) pp (by simpa [sphere_form,sphereTangent] using hu) (by simpa [sphere_form,sphereTangent] using hv),sphere_form]
    norm_num; field_simp

#print axioms gauss_trace
#print axioms two_factors
end AdS5CFT4.Moduli.IIB
