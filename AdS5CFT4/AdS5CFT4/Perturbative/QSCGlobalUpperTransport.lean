import AdS5CFT4.Perturbative.QSCKonishiHighHolomorphic
import AdS5CFT4.Perturbative.QSCKonishiHighAsymptotics

/-! Extend the actual high-upper-half-plane solution
downward by the physical finite mixed-matrix transfer.
The arbitrary height choice is rigorously irrelevant
and hence (in the next analytic bridge) introduces no
artificial discontinuity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
set_option backward.isDefEq.respectTransparency false

theorem rising_add(z:ℂ)(n m:ℕ):rising z (n+m)=rising (rising z n) m:=by unfold rising;push_cast;ring

def Above(H:ℝ)(z:ℂ):Prop:=H<z.im

theorem above_open(H:ℝ):IsOpen {z:ℂ|Above H z}:=isOpen_lt continuous_const Complex.continuous_im

theorem rising_im(z:ℂ)(n:ℕ):(rising z n).im=z.im+(n:ℝ):=by simp [rising,Complex.add_im,Complex.mul_im]

theorem above_rising(H:ℝ)(z:ℂ)(Z:Above H z)(n:ℕ):Above H (rising z n):=by
  unfold Above at Z ⊢
  rw [rising_im]
  have N:0≤(n:ℝ):=by positivity
  linarith

theorem above_exists(H:ℝ)(z:ℂ):∃n:ℕ,Above H (rising z n):=by
  obtain ⟨n,N⟩:=exists_nat_gt (H-z.im)
  refine ⟨n,?_⟩
  unfold Above
  rw [rising_im]
  linarith

def heightIndex(H:ℝ)(z:ℂ):ℕ:=by
  classical
  exact Nat.find (above_exists H z)

theorem heightIndex_spec(H:ℝ)(z:ℂ):Above H (rising z (heightIndex H z)):=by
  classical
  exact Nat.find_spec (above_exists H z)

theorem zChain_append(P R:ℂ→Vec4)(z:ℂ)(n m:ℕ):
    zChain P R z (n+m)=zChain P R z n*zChain P R (rising z n) m:=by
  induction m with
  | zero =>simp [zChain]
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,zChain,ih,zChain,rising_add,Matrix.mul_assoc]

theorem zChain_first(P R:ℂ→Vec4)(z:ℂ)(n:ℕ):
    zChain P R z (n+1)=zTransfer P R z*zChain P R (z+I) n:=by
  rw [Nat.add_comm n 1,zChain_append]
  simp [zChain,rising_zero,rising_succ]

def extendUpper(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)(z:ℂ):Mat4:=
  zChain P R z (heightIndex H z)*Q (rising z (heightIndex H z))

theorem above_iterate_equal_le(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)
    (F:∀z,Above H z→Q z=zTransfer P R z*Q (z+I))(z:ℂ)(n m:ℕ)(N:n≤m)(Z:Above H (rising z n)):
    zChain P R z n*Q (rising z n)=zChain P R z m*Q (rising z m):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le N
  have E:=regular_backward_identity P R Q (rising z n)
    (fun k=>F _ (above_rising _ _ Z k)) j
  rw [zChain_append,rising_add,Matrix.mul_assoc,←E]

theorem above_iterate_equal(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)
    (F:∀z,Above H z→Q z=zTransfer P R z*Q (z+I))(z:ℂ)(n m:ℕ)
    (Z:Above H (rising z n))(W:Above H (rising z m)):
    zChain P R z n*Q (rising z n)=zChain P R z m*Q (rising z m):=by
  rcases le_total n m with N|N
  · exact above_iterate_equal_le P R Q H F z n m N Z
  · exact (above_iterate_equal_le P R Q H F z m n N W).symm

theorem extend_at_any_height(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)
    (F:∀z,Above H z→Q z=zTransfer P R z*Q (z+I))(z:ℂ)(n:ℕ)(N:Above H (rising z n)):
    extendUpper P R Q H z=zChain P R z n*Q (rising z n):=
  above_iterate_equal P R Q H F z _ _ (heightIndex_spec H z) N

theorem extend_agrees_high(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)
    (F:∀z,Above H z→Q z=zTransfer P R z*Q (z+I))(z:ℂ)(Z:Above H z):
    extendUpper P R Q H z=Q z:=by
  rw [extend_at_any_height P R Q H F z 0 (by simpa [rising_zero] using Z),zChain,one_mul,rising_zero]

theorem extend_actual_transport(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)
    (F:∀z,Above H z→Q z=zTransfer P R z*Q (z+I))(z:ℂ):
    extendUpper P R Q H z=zTransfer P R z*extendUpper P R Q H (z+I):=by
  let n:=heightIndex H (z+I)
  have Z:Above H (rising z (n+1)):=by rw [←rising_translate];exact heightIndex_spec H (z+I)
  rw [extend_at_any_height P R Q H F z (n+1) Z,zChain_first,Matrix.mul_assoc,←rising_translate]
  rfl

theorem extend_determinant(P R:ℂ→Vec4)(Q:ℂ→Mat4)(H:ℝ)(c:ℂ)
    (N:∀z,0<z.im→R z⬝ᵥP z=0)(J:∀z,Above H z→det (Q z)=c)
    (z:ℂ)(Z:0<z.im):det (extendUpper P R Q H z)=c:=by
  unfold extendUpper
  rw [det_mul,actual_zChain_det _ _ _ _,one_mul,J _ (heightIndex_spec H z)]
  intro n
  apply N
  simp only [Complex.add_im,rising_im]
  have T:0≤(n:ℝ):=by positivity
  norm_num
  linarith

#print axioms extend_at_any_height
#print axioms extend_actual_transport
#print axioms extend_determinant
end AdS5CFT4.Perturbative.QSC.MixedQ
