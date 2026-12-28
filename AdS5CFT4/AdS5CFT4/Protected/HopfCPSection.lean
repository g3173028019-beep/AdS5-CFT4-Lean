import AdS5CFT4.Moduli.EqualRHopfGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual affine patch of the Hopf circle S⁵→CP². Four real
coordinates (Re z₁,Im z₁,Re z₂,Im z₂), unit six-vector [z₁,z₂,1]/√s.
The patch is local, not a global trivialization. Moduli's existing
physical ambient Hopf J, dot and contact calculus are reused
without rebuilding the old project. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real Finset
open AdS5CFT4.Moduli.EqualR (V dot complexJ dot_comm dot_add dot_addL dot_sub dot_subL dot_scale dot_scaleL J_orthogonal J_skew Reeb_tangent eta)
open scoped BigOperators
abbrev U:=Fin 4→ℝ
def d4(u v:U):ℝ:=∑i:Fin 4,u i*v i
def J4(u:U):U:=![-u 1,u 0,-u 3,u 2]
def m(u:U):V:=![u 0,u 1,u 2,u 3,1,0]
def w(v:U):V:=![v 0,v 1,v 2,v 3,0,0]
def S(u:U):ℝ:=1+d4 u u
def R(u:U):ℝ:=sqrt (S u)
def sectionPoint(u:U):V:=(R u)⁻¹ • m u
def sectionJet(u v:U):V:=(R u)⁻¹ • w v-(d4 u v/(R u)^3) • m u
lemma d4_self(u:U):0≤d4 u u:=sum_nonneg (fun _ _=>mul_self_nonneg _)
lemma S_pos(u:U):0<S u:=by unfold S;linarith [d4_self u]
lemma R_pos(u:U):0<R u:=sqrt_pos.mpr (S_pos u)
lemma R_sq(u:U):(R u)^2=S u:=sq_sqrt (S_pos u).le
lemma d4_comm(u v:U):d4 u v=d4 v u:=by unfold d4;simp_rw [mul_comm]
lemma lift_norm(u:U):dot (m u) (m u)=S u:=by simp [dot,m,S,d4,Fin.sum_univ_succ];ring
lemma lift_cross(u v:U):dot (m u) (w v)=d4 u v:=by simp [dot,m,w,d4,Fin.sum_univ_succ]
lemma lift_tangent(u v:U):dot (w u) (w v)=d4 u v:=by simp [dot,w,d4,Fin.sum_univ_succ]
lemma lift_J(u v:U):dot (complexJ (m u)) (w v)=d4 (J4 u) v:=by simp [dot,m,w,d4,J4,complexJ,Fin.sum_univ_succ]
lemma lift_curve(u v:U)(t:ℝ):m (u+t • v)=m u+t • w v:=by
  ext i;fin_cases i <;> simp [m,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
lemma S_curve(u v:U)(t:ℝ):S (u+t • v)=S u+2*t*d4 u v+t^2*d4 v v:=by
  simp [S,d4,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ];ring
lemma S_jet(u v:U):HasDerivAt (fun t:ℝ=>S (u+t • v)) (2*d4 u v) 0:=by
  simp_rw [S_curve]
  convert (((hasDerivAt_id (0:ℝ)).mul_const (2*d4 u v)).const_add (S u)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (d4 v v)) using 1
  · funext t;simp only [Pi.add_apply,id_eq];ring
  · ring
lemma R_jet(u v:U):HasDerivAt (fun t:ℝ=>R (u+t • v)) (d4 u v/R u) 0:=by
  have H: S (u+(0:ℝ) • v)≠0:=by simpa using (S_pos u).ne'
  have J:HasDerivAt (fun t:ℝ=>sqrt (S (u+t • v))) ((2*d4 u v)/(2*sqrt (S (u+(0:ℝ) • v)))) 0:=(S_jet u v).sqrt H
  convert J using 1 <;> simp [R,zero_smul] <;> ring
lemma m_jet(u v:U)(i:Fin 6):HasDerivAt (fun t:ℝ=>m (u+t • v) i) (w v i) 0:=by
  simp_rw [lift_curve,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (w v i)).const_add (m u i)
theorem actual_section_jet(u v:U)(i:Fin 6):
    HasDerivAt (fun t:ℝ=>sectionPoint (u+t • v) i) (sectionJet u v i) 0:=by
  have H:R (u+(0:ℝ) • v)≠0:=by simpa using (R_pos u).ne'
  have J:=(m_jet u v i).fun_div (R_jet u v) H
  have F:(fun t:ℝ=>sectionPoint (u+t • v) i)=(fun t:ℝ=>m (u+t • v) i/R (u+t • v)):=by funext t;simp [sectionPoint,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [F]
  convert J using 1
  simp [sectionJet,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [(R_pos u).ne'] <;> ring

theorem actual_unit_section(u:U):dot (sectionPoint u) (sectionPoint u)=1:=by
  rw [sectionPoint,dot_scaleL,dot_scale,lift_norm,←R_sq]
  field_simp [(R_pos u).ne'] <;> ring
theorem actual_tangent(u v:U):dot (sectionPoint u) (sectionJet u v)=0:=by
  rw [sectionPoint,sectionJet,dot_scaleL,dot_sub,dot_scale,dot_scale,lift_cross,lift_norm,←R_sq]
  field_simp [(R_pos u).ne'] <;> ring
theorem section_metric(u v z:U):dot (sectionJet u v) (sectionJet u z)=d4 v z/S u-(d4 u v*d4 u z)/(S u)^2:=by
  unfold sectionJet
  simp only [dot_subL,dot_scaleL,dot_sub,dot_scale,lift_tangent,lift_cross,dot_comm (w v) (m u),lift_norm]
  rw [←R_sq]
  field_simp [(R_pos u).ne'] <;> ring
lemma J_smul(a:ℝ)(x:V):complexJ (a • x)=a • complexJ x:=by
  ext i;fin_cases i <;>simp [complexJ,Pi.smul_apply,smul_eq_mul]
def connection(u v:U):ℝ:=d4 (J4 u) v/S u
theorem section_connection(u v:U):eta (sectionPoint u) (sectionJet u v)=connection u v:=by
  unfold eta sectionPoint sectionJet connection
  rw [J_smul,dot_scaleL,dot_sub,dot_scale,dot_scale,lift_J,dot_comm (complexJ (m u)) (m u),Reeb_tangent,←R_sq]
  field_simp [(R_pos u).ne'] <;> ring
#print axioms actual_section_jet
#print axioms actual_unit_section
#print axioms section_metric
#print axioms section_connection
end AdS5CFT4.Protected.HopfT
