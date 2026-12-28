import AdS5CFT4.Protected.HopfCPMetric

/-! Actual curvature of the CP² affine Hopf connection, not
assigned from a known Fubini–Study metric. Its exterior curl
uses genuine straight-line derivatives of the original A. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real Finset
open scoped BigOperators
lemma J4_add(u v:U)(t:ℝ):J4 (u+t • v)=J4 u+t • J4 v:=by
  ext i;fin_cases i <;> simp [J4,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
lemma J4_orth(u v:U):d4 (J4 u) (J4 v)=d4 u v:=by simp [J4,d4,Fin.sum_univ_succ];ring
lemma J4_skew(u v:U):d4 (J4 u) v= -d4 u (J4 v):=by simp [J4,d4,Fin.sum_univ_succ];ring
lemma d4_addLinear(u v w:U)(t:ℝ):d4 (u+t • v) w=d4 u w+t*d4 v w:=by
  simp [d4,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ];ring
lemma numerator_curve(u v z:U)(t:ℝ):d4 (J4 (u+t • v)) z=d4 (J4 u) z+t*d4 (J4 v) z:=by rw [J4_add,d4_addLinear]
lemma numerator_jet(u v z:U):HasDerivAt (fun t:ℝ=>d4 (J4 (u+t • v)) z) (d4 (J4 v) z) 0:=by
  simp_rw [numerator_curve]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d4 (J4 v) z)).const_add (d4 (J4 u) z)
def connectionVariation(u v z:U):ℝ:=d4 (J4 v) z/S u-2*d4 u v*d4 (J4 u) z/(S u)^2
theorem actual_connection_jet(u v z:U):HasDerivAt (fun t:ℝ=>connection (u+t • v) z) (connectionVariation u v z) 0:=by
  have H:S (u+(0:ℝ) • v)≠0:=by simpa using (S_pos u).ne'
  convert (numerator_jet u v z).fun_div (S_jet u v) H using 1 <;> simp [connectionVariation,connection,zero_smul] <;> field_simp [(S_pos u).ne'] <;> ring

def curvature(u v z:U):ℝ:=connectionVariation u v z-connectionVariation u z v
theorem actual_exterior_curl(u v z:U):deriv (fun t:ℝ=>connection (u+t • v) z) 0-
    deriv (fun t:ℝ=>connection (u+t • z) v) 0=curvature u v z:=by
  rw [(actual_connection_jet u v z).deriv,(actual_connection_jet u z v).deriv,curvature]
theorem actual_Kahler(u v z:U):curvature u v z=2*fs u (J4 v) z:=by
  unfold curvature connectionVariation fs
  rw [J4_skew z v,d4_comm z (J4 v),J4_orth,show d4 u (J4 v)=-d4 (J4 u) v by linarith [J4_skew u v]]
  ring

def cp1(r φ:ℝ):U:=![r*cos φ,r*sin φ,0,0]
def cp1Rad(φ:ℝ):U:=![cos φ,sin φ,0,0]
def cp1Ang(r φ:ℝ):U:=![-r*sin φ,r*cos φ,0,0]
lemma cp1_actual_r(r φ:ℝ)(i:Fin 4):HasDerivAt (fun t:ℝ=>cp1 t φ i) (cp1Rad φ i) r:=by
  fin_cases i
  · simpa [cp1,cp1Rad] using (hasDerivAt_id r).mul_const (cos φ)
  · simpa [cp1,cp1Rad] using (hasDerivAt_id r).mul_const (sin φ)
  · simpa [cp1,cp1Rad] using hasDerivAt_const r (0:ℝ)
  · simpa [cp1,cp1Rad] using hasDerivAt_const r (0:ℝ)
lemma cp1_actual_φ(r φ:ℝ)(i:Fin 4):HasDerivAt (fun t:ℝ=>cp1 r t i) (cp1Ang r φ i) φ:=by
  fin_cases i
  · simpa [cp1,cp1Ang] using (hasDerivAt_cos φ).const_mul r
  · simpa [cp1,cp1Ang] using (hasDerivAt_sin φ).const_mul r
  · simpa [cp1,cp1Ang] using hasDerivAt_const φ (0:ℝ)
  · simpa [cp1,cp1Ang] using hasDerivAt_const φ (0:ℝ)
lemma cp1_S(r φ:ℝ):S (cp1 r φ)=1+r^2:=by
  simp [S,d4,cp1,Fin.sum_univ_succ];linear_combination r^2*(cos_sq_add_sin_sq φ)
lemma cp1_A_r(r φ:ℝ):connection (cp1 r φ) (cp1Rad φ)=0:=by
  unfold connection;rw [cp1_S]
  have H:d4 (J4 (cp1 r φ)) (cp1Rad φ)=0:=by simp [d4,J4,cp1,cp1Rad,Fin.sum_univ_succ];ring
  rw [H,zero_div]
lemma cp1_A_φ(r φ:ℝ):connection (cp1 r φ) (cp1Ang r φ)=r^2/(1+r^2):=by
  unfold connection;rw [cp1_S];congr 1
  simp [d4,J4,cp1,cp1Ang,Fin.sum_univ_succ];linear_combination r^2*(cos_sq_add_sin_sq φ)
theorem cp1_true_curvature(r φ:ℝ):curvature (cp1 r φ) (cp1Rad φ) (cp1Ang r φ)=2*r/(1+r^2)^2:=by
  rw [actual_Kahler];unfold fs;rw [cp1_S]
  simp [d4,J4,cp1,cp1Rad,cp1Ang,Fin.sum_univ_succ]
  have H:0<1+r^2:=by positivity
  field_simp [H.ne']
  linear_combination (r*(1-r^2*(cos φ^2+sin φ^2)))*(cos_sq_add_sin_sq φ)
#print axioms actual_exterior_curl
#print axioms actual_Kahler
#print axioms cp1_true_curvature
end AdS5CFT4.Protected.HopfT
