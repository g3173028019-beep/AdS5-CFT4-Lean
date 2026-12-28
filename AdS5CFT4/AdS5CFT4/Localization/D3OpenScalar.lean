import AdS5CFT4.Localization.D3OpenGeometry
/-! # Actual transverse S⁵ scalar rank-one DBI Hessian
Fix the D3 AdS₂×S² position and use one S⁵ great-circle
angle: the target pullback differs by d(av)⊗d(av).
The WZ pullback of the background C₄ has no such change
(one internal direction cannot pull back an internal 4-form).
The exact matrix determinant lemma gives the genuine finite
amplitude DBI variation with fixed background flux. The
symmetric inverse appears even though g+F is nonsymmetric.
The same Hessian holds for any one of five internal tangent
directions; the SO(5) off-diagonal terms vanish by its round
target tangent product.
-/
noncomputable section
open Real Matrix Filter
open scoped Topology Matrix
namespace AdS5CFT4.Localization.D3Open

abbrev V:=Fin 4→ℝ
def outer(v w:V):M:=replicateCol Unit v*replicateRow Unit w
def pairing(v:V):ℝ:= -v 0^2+v 1^2+v 2^2+v 3^2
def perturbed(c s a:ℝ)(v:V):M:=raw c s+outer (a • v) (a • v)

theorem outer_entry(v w:V)(i j:Fin 4):outer v w i j=v i*w j:=by
  simp [outer,Matrix.mul_apply,replicateCol,replicateRow]
theorem actual_pairing(c s a:ℝ)(v:V):
    (a • v) ⬝ᵥ (rawInv c s *ᵥ (a • v))=a^2*pairing v/s^2:=by
  simp [rawInv,pairing,dotProduct,Matrix.mulVec,Fin.sum_univ_succ]
  ring
theorem factorization {c s:ℝ}(C:c≠0)(S:s≠0)(H:c^2-s^2=1)(a:ℝ)(v:V):
    perturbed c s a v=raw c s * (1+outer (rawInv c s *ᵥ (a • v)) (a • v)):=by
  unfold perturbed outer
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.replicateCol_mulVec,←Matrix.mul_assoc,
    ←Matrix.mul_assoc,raw_inverse C S H,Matrix.one_mul]
theorem actual_det_perturbed {c s:ℝ}(C:c≠0)(S:s≠0)(H:c^2-s^2=1)(a:ℝ)(v:V):
    (perturbed c s a v).det=(raw c s).det*(1+a^2*pairing v/s^2):=by
  rw [factorization C S H,Matrix.det_mul,outer,Matrix.det_one_add_replicateCol_mul_replicateRow,actual_pairing]

def volume(u a:ℝ)(v:V):ℝ:=sqrt (- (perturbed (cosh u) (sinh u) a v).det)
def coefficient(u:ℝ)(v:V):ℝ:=cosh u*sinh u*pairing v
theorem amplitude_volume {u:ℝ}(U:0 < u)(a:ℝ)(v:V):
    volume u a v=cosh u*sinh u^3*sqrt (1+a^2*pairing v/sinh u^2):=by
  have C:=cosh_pos u
  have S:=sinh_pos_iff.mpr U
  unfold volume
  rw [actual_det_perturbed C.ne' S.ne' (cosh_sq_sub_sinh_sq u),←neg_mul,actual_det,
    sqrt_mul (by positivity)]
  rw [show sqrt (cosh u^2*sinh u^6)=cosh u*sinh u^3 by
    rw [←actual_det];exact actual_volume U]
theorem background_volume {u:ℝ}(U:0 < u)(v:V):volume u 0 v=cosh u*sinh u^3:=by
  rw [amplitude_volume U]
  simp
theorem actual_hessian {u:ℝ}(U:0 < u)(v:V):
    Tendsto (fun a↦2*(volume u a v-volume u 0 v)/a^2) (𝓝[≠] 0)
      (𝓝 (coefficient u v)):=by
  have S:=sinh_pos_iff.mpr U
  let b:=pairing v/sinh u^2
  let c:=cosh u*sinh u^3
  have H:ContinuousAt (fun a:ℝ↦2*c*b/(sqrt (1+a^2*b)+1)) 0:=by
    fun_prop (disch:=simp)
  have P:Tendsto (fun a:ℝ↦2*c*b/(sqrt (1+a^2*b)+1)) (𝓝[≠] 0)
      (𝓝 (coefficient u v)):=by
    have E:2*c*b/(sqrt (1+(0:ℝ)^2*b)+1)=coefficient u v:=by
      simp [b,c,coefficient]
      field_simp [S.ne'];ring
    rw [←E]
    exact H.tendsto.mono_left nhdsWithin_le_nhds
  have J:∀ᶠ a:ℝ in 𝓝[≠] 0,0<1+a^2*b:=by
    apply mem_nhdsWithin_of_mem_nhds
    have F:ContinuousAt (fun a:ℝ↦1+a^2*b) 0:=by fun_prop
    exact F.eventually (eventually_gt_nhds (by norm_num : 0 < 1+(0:ℝ)^2*b))
  apply P.congr'
  filter_upwards [self_mem_nhdsWithin,J] with a A B
  have A0:a≠0:=A
  rw [amplitude_volume U,background_volume U]
  rw [show a^2*pairing v/sinh u^2=a^2*b by unfold b;ring]
  have Q:0<sqrt (1+a^2*b)+1:=by positivity
  change 2*c*b/(sqrt (1+a^2*b)+1)=2*(c*sqrt (1+a^2*b)-c)/a^2
  apply (div_eq_div_iff Q.ne' (pow_ne_zero 2 A0)).mpr
  have T:∀ a b c r:ℝ,r^2=1+a^2*b→
      2*c*b*a^2=2*(c*r-c)*(r+1):=by
    intro a b c r E
    linear_combination (-2*c)*E
  exact T a b c _ (sq_sqrt B.le)
#print axioms actual_det_perturbed
#print axioms actual_hessian
end AdS5CFT4.Localization.D3Open
