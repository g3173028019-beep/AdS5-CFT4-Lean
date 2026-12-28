import AdS5CFT4.Localization.D3Electric
/-! # Exact fixed-electric-displacement scalar action for the S² zero mode
Wick rotate the worldvolume time and continue the background electric
two-form to iE. For a transverse internal great-circle angle with
orthonormal AdS₂ derivatives ap,aq, the actual Euclidean DBI determinant
contains c⁴+c²a²(p²+q²)-E², c=cosh u. The wrapped sphere contributes
sinh⁴ u. The fixed-charge Legendre transform can be computed for
every amplitude, not merely assuming that fixed-E gives the same
quadratic action. The background WZ pullback is unchanged.
-/
noncomputable section
open Real Matrix Set
namespace AdS5CFT4.Localization.D3OpenElectric

def plane(c a p q E:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  !![((c^2+a^2*p^2:ℝ):ℂ),((a^2*p*q:ℝ):ℂ)+Complex.I*E;
    ((a^2*p*q:ℝ):ℂ)-Complex.I*E,((c^2+a^2*q^2:ℝ):ℂ)]
def drive(c a p q:ℝ):ℝ:=sqrt (c^4+c^2*a^2*(p^2+q^2))
theorem actual_plane(c a p q E:ℝ):
    (plane c a p q E).det=((drive c a p q^2-E^2:ℝ):ℂ):=by
  rw [plane,Matrix.det_fin_two]
  change (((c^2+a^2*p^2:ℝ):ℂ)*((c^2+a^2*q^2:ℝ):ℂ)-
    (((a^2*p*q:ℝ):ℂ)+Complex.I*E)*(((a^2*p*q:ℝ):ℂ)-Complex.I*E))=_
  unfold drive
  rw [sq_sqrt (by positivity)]
  push_cast
  have I:=Complex.I_sq
  ring_nf
  linear_combination ((E:ℂ)^2)*I
theorem drive_positive {c:ℝ}(C:0 < c)(a p q:ℝ):0 < drive c a p q:=by unfold drive;positivity
theorem drive_sq(c a p q:ℝ):drive c a p q^2=c^4+c^2*a^2*(p^2+q^2):=by
  unfold drive;exact sq_sqrt (by positivity)
theorem drive_scale {c:ℝ}(C:0 < c)(a p q:ℝ):
    drive c a p q=c^2*sqrt (1+(a/c)^2*(p^2+q^2)):=by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  field_simp [C.ne']
def full(c s a p q E:ℝ):Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ:=
  Matrix.fromBlocks (plane c a p q E) 0 0 (Matrix.diagonal fun _:Fin 2↦((s^2:ℝ):ℂ))
theorem actual_full_det(c s a p q E:ℝ):
    (full c s a p q E).det=((s^4*(drive c a p q^2-E^2):ℝ):ℂ):=by
  rw [full,Matrix.det_fromBlocks_zero₂₁,actual_plane,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  push_cast
  ring
theorem actual_full_volume(c s a p q E:ℝ)(H:0≤drive c a p q^2-E^2):
    sqrt ((full c s a p q E).det.re)=s^2*sqrt (drive c a p q^2-E^2):=by
  rw [actual_full_det,Complex.ofReal_re,sqrt_mul (by positivity)]
  rw [show sqrt (s^4)=s^2 by
    rw [show s^4=(s^2)^2 by ring,sqrt_sq (sq_nonneg s)]]
def term(u κ Q E:ℝ):ℝ:=κ*E+sinh u^2*sqrt (Q^2-E^2)
def optimum(u κ Q:ℝ):ℝ:=WilsonD3.amplitude u κ*Q
def shellField(u κ Q:ℝ):ℝ:=Q*WilsonD3.field u κ
theorem fixed_charge_bound(u κ:ℝ){Q E:ℝ}(P:0 < Q)(H:E∈Icc (-Q) Q):
    term u κ Q E≤optimum u κ Q:=by
  have K:E/Q∈Icc (-1:ℝ) 1:=⟨(le_div_iff₀ P).mpr (by simpa using H.1),(div_le_iff₀ P).mpr (by simpa using H.2)⟩
  have J:=WilsonD3.legendre_bound u κ K
  have C:=cosh_pos u
  have L:0≤1-(E/Q)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr K.2) (by linarith [K.1] : 0≤1+E/Q)]
  have R:sqrt (Q^2-E^2)=Q*sqrt (1-(E/Q)^2):=by
    have R0:0≤Q^2-E^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr H.2) (by linarith [H.1] : 0≤Q+E)]
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt R0,mul_pow,sq_sqrt L]
    field_simp <;> ring
  unfold WilsonD3.dbi WilsonD3.energy at J
  have T:κ*(E/Q)+sinh u^2*sqrt (1-(E/Q)^2)≤WilsonD3.amplitude u κ:=by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos C)).mp
    nlinarith only [J]
  unfold term optimum
  rw [R]
  have V:=mul_le_mul_of_nonneg_right T P.le
  have D:E/Q*Q=E:=div_mul_cancel₀ E P.ne'
  calc
    _=(κ*(E/Q)+sinh u^2*sqrt (1-(E/Q)^2))*Q:=by rw [add_mul,mul_assoc,D];ring
    _≤_:=V

theorem fixed_charge_attains{u κ Q:ℝ}(U:0 < u)(K:0 < κ)(P:0 < Q):
    shellField u κ Q∈Icc (-Q) Q ∧ term u κ Q (shellField u κ Q)=optimum u κ Q:=by
  have H:=WilsonD3.electric_on_shell U K
  have Z0:0≤1+WilsonD3.field u κ:=by linarith [H.1.1]
  have Z:0≤1-WilsonD3.field u κ^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr H.1.2.le) Z0]
  have A:0≤Q^2-(Q*WilsonD3.field u κ)^2:=by nlinarith [mul_nonneg (sq_nonneg Q) Z]
  have R:sqrt (Q^2-(Q*WilsonD3.field u κ)^2)=Q*sqrt (1-WilsonD3.field u κ^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt A,mul_pow,mul_pow,sq_sqrt Z];ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold shellField
    simpa using mul_le_mul_of_nonneg_left H.1.1.le P.le
  · unfold shellField
    simpa using mul_le_mul_of_nonneg_left H.1.2.le P.le
  · have C:=cosh_pos u
    rcases H with ⟨_,J⟩
    unfold WilsonD3.dbi WilsonD3.energy at J
    have T:κ*WilsonD3.field u κ+sinh u^2*sqrt (1-WilsonD3.field u κ^2)=WilsonD3.amplitude u κ:=by
      apply (mul_left_cancel₀ (sq_pos_of_pos C).ne')
      nlinarith only [J]
    unfold term optimum shellField
    rw [R,←T]
    ring

/-- On the noncollapsed BPS charge κ=sinh u, the actual fixed-charge
Euclidean scalar Routhian is c³s√(1+a²|∇θ|²/c²), not the fixed-E
expression c s³√(1+a²|∇θ|²/s²). The two Hessians agree. -/
theorem saddle_routhian{u:ℝ}(U:0 < u)(a p q:ℝ):
    optimum u (sinh u) (drive (cosh u) a p q)=
      sinh u*cosh u^3*sqrt (1+(a/cosh u)^2*(p^2+q^2)):=by
  rw [optimum,WilsonD3.saddle_amplitude U.le,drive_scale (cosh_pos u)]
  ring
#print axioms actual_plane
#print axioms fixed_charge_bound
#print axioms fixed_charge_attains
#print axioms saddle_routhian
end AdS5CFT4.Localization.D3OpenElectric
