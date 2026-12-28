import AdS5CFT4.Perturbative.SMTCurrentReadout

/-! Exact color singlet constraint of the finite-cutoff SMT
mode theory. The zero Fourier current acts by the literal
adjoint matrix commutator on every mode and therefore kills
every genuine multitrace. Positive l interaction is a sum of
measured q_l norm squares with positive 1/l factors; the
zero-current constraint is separate, not an infinite weight. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.Gaussian BargmannTransport
open scoped Kronecker
variable {α:Type*}[Fintype α][DecidableEq α]

def liftDeriv(A:Matrix α α ℂ):Derivation ℂ (P α) (P α):=
  ∑j:α,lift1 A (X j) • pderiv j

theorem liftDeriv_action(A:Matrix α α ℂ)(p:P α):
    liftDeriv A p=lift1 A p:=by
  unfold liftDeriv
  simpa using (lift1_from_columns A p).symm

variable {ι:Type*}[Fintype ι][DecidableEq ι]

def qDeriv(K l:ℕ)(i j:ι):Derivation ℂ (P (ModeColor K ι)) (P (ModeColor K ι)):=
  liftDeriv (chargeCoeff K l i j)

theorem qDeriv_action(K l:ℕ)(i j:ι)(p:P (ModeColor K ι)):
    qDeriv K l i j p=current K l i j p:=liftDeriv_action _ _

def field(K:ℕ)(n:Fin (K+1)):Matrix ι ι (P (ModeColor K ι)):=fun a b=>X (n,a,b)

def gaugeUnit(K:ℕ)(i j:ι):Matrix ι ι (P (ModeColor K ι)):=Matrix.single j i 1
def gaugeDMat(K:ℕ)(i j:ι)(M:Matrix ι ι (P (ModeColor K ι))):Matrix ι ι (P (ModeColor K ι)):=
  fun a b=>qDeriv K 0 i j (M a b)

theorem actual_q0_field(K:ℕ)(i j:ι)(n:Fin (K+1)):
    gaugeDMat K i j (field K n)=gaugeUnit K i j*field K n-field K n*gaugeUnit K i j:=by
  apply Matrix.ext
  intro a b
  have E:lowered K 0 n=n:=by apply Fin.ext; simp [lowered]
  simp only [gaugeDMat,field,qDeriv_action,physical_current_creation,Nat.zero_le,if_true,E,
    gaugeUnit,Matrix.sub_apply,Matrix.mul_apply,Matrix.single_apply]
  congr 1
  · by_cases h:a=j
    · simp [delta,h,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
    · simp [delta,h,Ne.symm h]
  · by_cases h:b=i
    · simp [delta,h,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
    · simp [delta,h,Ne.symm h]

theorem dMat_mul(K:ℕ)(i j:ι)(M N:Matrix ι ι (P (ModeColor K ι))):
    gaugeDMat K i j (M*N)=gaugeDMat K i j M*N+M*gaugeDMat K i j N:=by
  apply Matrix.ext
  intro a b
  simp only [gaugeDMat,Matrix.mul_apply,map_sum,Derivation.leibniz,smul_eq_mul,
    Matrix.add_apply,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _=>by ring)

theorem dMat_unit(K:ℕ)(i j:ι):
    gaugeDMat K i j (1:Matrix ι ι (P (ModeColor K ι)))=0:=by
  apply Matrix.ext
  intro a b
  by_cases h:a=b <;>simp [gaugeDMat,Matrix.one_apply,h]

def modeWord(K:ℕ)(W:List (Fin (K+1))):Matrix ι ι (P (ModeColor K ι)):=(W.map (field K)).prod

theorem measured_gauge_word(K:ℕ)(i j:ι)(W:List (Fin (K+1))):
    gaugeDMat K i j (modeWord K W)=
      gaugeUnit K i j*modeWord K W-modeWord K W*gaugeUnit K i j:=by
  induction W with
  | nil=>simp [modeWord,dMat_unit]
  | cons n W ih=>
    change gaugeDMat K i j (field K n*modeWord K W)=_
    rw [dMat_mul,actual_q0_field,ih]
    simp only [modeWord,List.map_cons,List.prod_cons,Matrix.mul_assoc,sub_mul,mul_sub]
    abel

theorem physical_trace_singlet(K:ℕ)(i j:ι)(W:List (Fin (K+1))):
    current K 0 i j (modeWord K W).trace=0:=by
  rw [←qDeriv_action]
  have A(M:Matrix ι ι (P (ModeColor K ι))):
      qDeriv K 0 i j M.trace=(gaugeDMat K i j M).trace:=by
    simp [Matrix.trace,Matrix.diag,gaugeDMat,map_sum]
  rw [A,measured_gauge_word,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

def modeMulti(K:ℕ)(W:List (List (Fin (K+1)))):P (ModeColor K ι):=
  (W.map (fun w=>(modeWord K w).trace)).prod

theorem physical_multitrace_singlet(K:ℕ)(i j:ι)(W:List (List (Fin (K+1)))):
    current K 0 i j (modeMulti (ι:=ι) K W)=0:=by
  rw [←qDeriv_action]
  induction W with
  | nil=>simp [modeMulti]
  | cons w W ih=>
    change qDeriv K 0 i j ((modeWord K w).trace*modeMulti K W)=_
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,qDeriv_action,physical_trace_singlet]
    simp

theorem whole_interaction_positive(K:ℕ)(p:P (ModeColor K ι)):
    0≤(inner p (physicalInteraction K p)).re:=by
  unfold physicalInteraction
  simp only [inner_sum_right,PPWave.gram_scalar_right,Complex.re_sum]
  apply Finset.sum_nonneg
  intro l _
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (by positivity) (physical_block_positive K l p)

#print axioms actual_q0_field
#print axioms physical_multitrace_singlet
#print axioms whole_interaction_positive
end AdS5CFT4.Perturbative.SMT
