import AdS5CFT4.Moduli.CoulombYukawaSphereTrace
/-! Selected canonical chiral particle/antiparticle rest block of
one massive W fermion, with the original finite-color chiral Yukawa
mass U(n). The standard canonical Weyl kinetic pairing is used in
this fixed spin-polarization block; both spin polarizations of the
full W multiplet are not independently assigned to this block.
The positive frame and projector are literal finite matrices. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Complex Real
open scoped Matrix InnerProductSpace BigOperators

abbrev I4:=Fin 4
abbrev I8:=I4⊕I4
abbrev M4:=Matrix I4 I4 ℂ
abbrev M8:=Matrix I8 I8 ℂ
abbrev Frame:=Matrix I8 I4 ℂ

def vstack (A B:M4):Frame:=fun i=>Sum.elim A B i

@[simp] theorem stack_inl (A B:M4)(i j:I4):vstack A B (.inl i) j=A i j:=rfl
@[simp] theorem stack_inr (A B:M4)(i j:I4):vstack A B (.inr i) j=B i j:=rfl

theorem stack_gram(A B C D:M4):
    (vstack A B)ᴴ*vstack C D=Aᴴ*C+Bᴴ*D:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,stack_inl,stack_inr,Matrix.add_apply]

theorem stack_adjoint (A B C D:M4):
    vstack A B*(vstack C D)ᴴ=fromBlocks (A*Cᴴ) (A*Dᴴ) (B*Cᴴ) (B*Dᴴ):=by
  ext i j
  cases i <;>cases j <;>simp [Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem block_stack (A B C D E F:M4):
    fromBlocks A B C D*vstack E F=vstack (A*E+B*F) (C*E+D*F):=by
  ext i j
  cases i <;>simp [Matrix.mul_apply,Fintype.sum_sum_type]

def unitH (U:M4):M8:=fromBlocks 0 U Uᴴ 0
def restH (m:ℝ)(n:E6):M8:=(m:ℂ) • unitH (massMap n)

theorem actual_mass_block (m:ℝ)(n:E6):
    restH m n=unitH (massMap (m • n)):=by
  have E:massMap (m • n)=(m:ℂ) • massMap n:=by
    change massLinear (m • n)=(m:ℂ) • massLinear n
    rw [map_smul]
    rfl
  rw [E]
  ext i j
  cases i <;>cases j <;>simp [restH,unitH,Matrix.conjTranspose_smul,Complex.star_def]

theorem unitH_hermitian (U:M4):(unitH U)ᴴ=unitH U:=by
  rw [unitH,fromBlocks_conjTranspose]
  simp

theorem unitary_left {n:E6}(hn:‖n‖=1):(massMap n)ᴴ*massMap n=1:=by
  exact Matrix.mem_unitaryGroup_iff'.mp (mass_unitary hn)

theorem unitary_right {n:E6}(hn:‖n‖=1):massMap n*(massMap n)ᴴ=1:=
  Matrix.mem_unitaryGroup_iff.mp (mass_unitary hn)

theorem unitH_square {n:E6}(hn:‖n‖=1):unitH (massMap n)*unitH (massMap n)=1:=by
  rw [unitH,fromBlocks_multiply]
  simp [unitary_left hn,unitary_right hn,Matrix.fromBlocks_one]

theorem restH_square {n:E6}(hn:‖n‖=1)(m:ℝ):restH m n*restH m n=(m^2:ℂ) • (1:M8):=by
  unfold restH
  rw [Matrix.smul_mul,Matrix.mul_smul,unitH_square hn,smul_smul]
  push_cast
  ring

def amp:ℂ:=((Real.sqrt 2)⁻¹:ℝ)
def positiveFrame (U:M4):Frame:=amp • vstack U 1
def negativeFrame (U:M4):Frame:=amp • vstack (-U) 1
def plusProjector(U:M4):M8:=(1/2:ℂ) • (1+unitH U)

theorem amp_square:amp*amp=(1/2:ℂ):=by
  have h:Real.sqrt (2:ℝ)≠0:= by positivity
  have p:((Real.sqrt (2:ℝ))⁻¹)^2=1/2:=by
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold amp
  rw [←Complex.ofReal_mul,←pow_two,p]
  norm_num

theorem amp_star:star amp=amp:=by simp [amp,Complex.star_def]

theorem positive_metric {n:E6}(hn:‖n‖=1):
    (positiveFrame (massMap n))ᴴ*positiveFrame (massMap n)=1:=by
  unfold positiveFrame
  rw [Matrix.conjTranspose_smul,amp_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,amp_square,
    stack_gram,unitary_left hn]
  simp
  rw [←add_smul,show (2⁻¹:ℂ)+2⁻¹=1 by norm_num,one_smul]

theorem plus_eigen {n:E6}(hn:‖n‖=1):
    unitH (massMap n)*positiveFrame (massMap n)=positiveFrame (massMap n):=by
  unfold unitH positiveFrame
  rw [Matrix.mul_smul,block_stack,unitary_left hn]
  simp

theorem minus_eigen {n:E6}(hn:‖n‖=1):
    unitH (massMap n)*negativeFrame (massMap n)= -(negativeFrame (massMap n)):=by
  unfold unitH negativeFrame
  rw [Matrix.mul_smul,block_stack]
  simp only [zero_mul,mul_one,zero_add,add_zero,Matrix.mul_neg,unitary_left hn]
  ext i j
  cases i <;>simp [Matrix.smul_apply,smul_eq_mul]

theorem positive_projector {n:E6}(hn:‖n‖=1):
    positiveFrame (massMap n)*(positiveFrame (massMap n))ᴴ=plusProjector (massMap n):=by
  unfold positiveFrame plusProjector
  rw [Matrix.conjTranspose_smul,amp_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,amp_square,
    stack_adjoint,unitary_right hn]
  congr 1
  ext i j
  cases i <;>cases j <;>simp [unitH,Matrix.one_apply]

theorem projector_idempotent {n:E6}(hn:‖n‖=1):
    plusProjector (massMap n)*plusProjector (massMap n)=plusProjector (massMap n):=by
  rw [←positive_projector hn]
  let Q:=positiveFrame (massMap n)
  change Q*Qᴴ*(Q*Qᴴ)=Q*Qᴴ
  calc
    _=Q*(Qᴴ*Q)*Qᴴ:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [show Qᴴ*Q=1 from positive_metric hn,Matrix.mul_one]

/-- The four positive frame columns genuinely parametrize the positive
eigenspace: every selected positive vector is reproduced by its
orthogonal projection and all frame coefficients are independent. -/
theorem actual_positive_space {n:E6}(hn:‖n‖=1)(v:I8→ℂ):
    (unitH (massMap n)).mulVec v=v →
      (positiveFrame (massMap n)).mulVec ((positiveFrame (massMap n))ᴴ.mulVec v)=v:=by
  intro h
  rw [Matrix.mulVec_mulVec,positive_projector hn]
  unfold plusProjector
  rw [Matrix.smul_mulVec,Matrix.add_mulVec,h,Matrix.one_mulVec]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

#print axioms actual_mass_block
#print axioms restH_square
#print axioms positive_metric
#print axioms positive_projector
#print axioms actual_positive_space
end AdS5CFT4.Moduli.YukawaWinding.Berry
