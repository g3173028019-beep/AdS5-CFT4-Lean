import AdS5CFT4.Perturbative.SL2GeneralFiniteLog

/-! The finite-coupling log branches exponentiate to the actual
asymptotic SL(2) physical complex equation, with the self sign retained.
No logarithmic singularity at coincident roots is used in the proof;
the physical selected branch remains distinct by local continuity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Complex Finset BES MagnonRep BetheFiniteG
open AdS5CFT4.Perturbative.XXX.Counting
open scoped ComplexConjugate

theorem actual_Wr_weak {g:ℝ}(G:|g|≤1/4)(p q:ℝ):3/4≤Wr g (p,q):=by
  have H:|amplitude g p*amplitude g q*Real.cos ((p-q)/2)|≤1/4:=by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (amp_weak G p) (amp_weak G q) (abs_nonneg _) (by norm_num))
      (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  unfold Wr
  dsimp only
  linarith [(abs_le.mp H).2]

theorem scatter_actual {g:ℝ}(G:|g|≤1/4)(t s:ℝ):
    MagnonRep.phase (-2*scatterLog g t s)= -factorSL2 g (momentum t,momentum s):=by
  let p:=momentum t
  let q:=momentum s
  let d:=physicalU g t-physicalU g s
  have A:factor 1 d= -MagnonRep.phase (-2*Real.arctan d):=by
    rw [factor_phase (by norm_num:(0:ℝ)<1)]
    unfold MagnonRep.phase XXX.Counting.theta
    simp only [div_one]
    congr 2 <;>push_cast <;>ring
  have A':MagnonRep.phase (-2*Real.arctan d)= -factor 1 d:=by rw [A,neg_neg]
  have B:pairFactor g p q= factor 1 d*MagnonRep.phase (2*BES.theta g p q):=by
    unfold pairFactor factor
    change (((rapidity g p-rapidity g q:ℝ):ℂ)+I)/(((rapidity g p-rapidity g q:ℝ):ℂ)-I)*
      MagnonRep.phase (2*BES.theta g p q)=_
    rw [actualU,actualU]
    unfold d
    push_cast
    norm_num
  have E:=extra_phase g (p,q) (by linarith [actual_Wr_weak G p q])
  change MagnonRep.phase (-2*(Real.arctan d+BES.theta g p q-extra g (p,q)/2))=_
  rw [show -2*(Real.arctan d+BES.theta g p q-extra g (p,q)/2)=
    (-2*Real.arctan d)+ (2*BES.theta g p q+ -4*BES.theta g p q)+extra g (p,q) by ring,
    phase_add,phase_add,phase_add,A',E]
  unfold factorSL2
  rw [B]
  ring

theorem momentum_actual_phase(t:ℝ):MagnonRep.phase (momentum t)= -MagnonRep.phase (-2*Real.arctan (2*t)):=by
  unfold momentum
  rw [sub_eq_add_neg,phase_add]
  have H:MagnonRep.phase π= -1:=by unfold MagnonRep.phase;exact Complex.exp_pi_mul_I
  rw [H,neg_one_mul,show -(2*Real.arctan (2*t))= -2*Real.arctan (2*t) by ring]

def physicalBethe {n:ℕ}(g:ℝ)(L:ℕ)(r:Fin n→ℝ)(i:Fin n):Prop:=
    MagnonRep.phase (momentum (r i))^L*(∏j,factorSL2 g (momentum (r i),momentum (r j))) = -1

theorem log_product {n L:ℕ}{g:ℝ}(G:|g|≤1/4)(r:Fin n→ℝ)(i:Fin n):
    MagnonRep.phase (momentum (r i))^L*(∏j,factorSL2 g (momentum (r i),momentum (r j)))=
      (-1:ℂ)^(L+n)*MagnonRep.phase (-2*logMap L (g,r) i):=by
  have S: (∏j:Fin n,factorSL2 g (momentum (r i),momentum (r j)))=
      (-1:ℂ)^n*MagnonRep.phase (-2*∑j,scatterLog g (r i) (r j)):=by
    have H(j:Fin n):factorSL2 g (momentum (r i),momentum (r j))=
        (-1:ℂ)*MagnonRep.phase (-2*scatterLog g (r i) (r j)):=by rw [scatter_actual G,neg_one_mul,neg_neg]
    simp_rw [H,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    unfold MagnonRep.phase
    rw [←Complex.exp_sum,mul_sum]
    congr 2
    push_cast
    simp_rw [sum_mul]
  rw [momentum_actual_phase,S,neg_eq_neg_one_mul,mul_pow,pow_add]
  have T(x:ℝ)(L:ℕ):MagnonRep.phase x^L=MagnonRep.phase ((L:ℝ)*x):=by
    unfold MagnonRep.phase
    rw [←Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [T]
  unfold logMap
  rw [show -2*((L:ℝ)*Real.arctan (2*r i)+∑j,scatterLog g (r i) (r j))=
    (L:ℝ)*(-2*Real.arctan (2*r i))+ -2*∑j,scatterLog g (r i) (r j) by ring,phase_add]
  ring

theorem actual_grid_finite {n L:ℕ}{g:ℝ}(G:|g|≤1/4)(k:Fin n→Fin (L-1))(r:Fin n→ℝ)
    (H:∀i,logMap L (g,r) i=General.target (General.gridOffset k) i):
    ∀i,physicalBethe g L r i:=by
  intro i
  unfold physicalBethe
  rw [log_product G,H]
  have E:MagnonRep.phase (-2*General.target (General.gridOffset k) i)*(-1:ℂ)^L=(-1:ℂ)^(n+1):=by
    unfold MagnonRep.phase
    have F:=General.grid_phase_exp k i
    push_cast at F ⊢
    convert F using 3 <;>ring
  rw [pow_add]
  calc
    _=(-1:ℂ)^n*(MagnonRep.phase (-2*General.target (General.gridOffset k) i)*(-1:ℂ)^L):=by ring
    _=(-1:ℂ)^n*((-1:ℂ)^(n+1)):=by rw [E]
    _=-1:=by rw [←pow_add,show n+(n+1)=2*n+1 by omega,pow_succ,pow_mul];norm_num

#print axioms actual_grid_finite
end AdS5CFT4.Perturbative.SL2.Finite
