import AdS5CFT4.Perturbative.BETHEFiniteGPhase
/-! # An actual level-matched integer two-magnon solution for long ABA chains.
At any fixed positive mode n, for all sufficiently large integer L, the
genuine BDS+BES phase has a real nonzero pair p,-p. The existence and
momentum error use a single length threshold uniform for |g|≤G. The
asymptotic quantization is an input, not the exact finite-volume theory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Complex MagnonRep BES
set_option backward.isDefEq.respectTransparency false
def count(g:ℝ)(L:ℕ)(p:ℝ):ℝ:=(L:ℝ)*p-scatteringAngle g p
def pairFactor(g p q:ℝ):ℂ:=
  ((((rapidity g p-rapidity g q:ℝ):ℂ)+Complex.I)/
    (((rapidity g p-rapidity g q:ℝ):ℂ)-Complex.I))*phase (2*theta g p q)
def root(g:ℝ)(L:ℕ)(p:ℝ):Prop:=
  phase p^L=pairFactor g p (-p) ∧ phase (-p)^L=pairFactor g (-p) p ∧
    phase p*phase (-p)=1
theorem scattering_actual(g p:ℝ)(P:0<p)(Q:p≤1):
    phase (scatteringAngle g p)=pairFactor g p (-p):=by
  unfold scatteringAngle pairFactor
  rw [phase_add,bare_phase_actual g p P Q]
theorem rational_no_pole(u:ℝ):((u:ℂ)-Complex.I)≠0:=by
  intro H
  have E:=congrArg Complex.im H
  simp at E
theorem pairFactor_unitary(g p q:ℝ):pairFactor g p q*pairFactor g q p=1:=by
  let u:=rapidity g p-rapidity g q
  have E:rapidity g q-rapidity g p= -u:=by unfold u;ring
  have H:=rational_no_pole u
  have J:=rational_no_pole (-u)
  unfold pairFactor
  rw [theta_exchange g p q,E]
  change (((u:ℂ)+I)/((u:ℂ)-I))*phase (2*theta g p q)*
    ((((-u:ℝ):ℂ)+I)/(((-u:ℝ):ℂ)-I)*phase (2*(-theta g p q)))=1
  have C:phase (2*theta g p q)*phase (2*(-theta g p q))=1:=by
    rw [←phase_add,show 2*theta g p q+2*(-theta g p q)=0 by ring];simp [phase]
  rw [mul_mul_mul_comm,C,mul_one]
  field_simp [H,J]
  push_cast;ring
theorem full_cyclic_root(g:ℝ)(L n:ℕ)(p:ℝ)(P:0<p)(Q:p≤1)
    (E:count g L p=2*π*(n:ℝ)):root g L p:=by
  have Z:phase (2*π)=1:=by rw [show 2*π=π+π by ring,phase_add,phase_pi];norm_num
  have V:phase (2*π*(n:ℝ))=1:=by rw [mul_comm,←phase_nat_power,Z,one_pow]
  have A:(L:ℝ)*p=2*π*(n:ℝ)+scatteringAngle g p:=by unfold count at E;linarith
  have B:phase p^L=pairFactor g p (-p):=by
    rw [phase_nat_power,A,phase_add,V,one_mul,scattering_actual g p P Q]
  have C:=pairFactor_unitary g p (-p)
  have U:phase p^L*phase (-p)^L=1:=by
    rw [←mul_pow,←phase_add,add_neg_cancel];simp [phase]
  refine ⟨B,?_,?_⟩
  · rw [B] at U
    have D:pairFactor g p (-p)≠0:=by intro K;rw [K,zero_mul] at C;exact zero_ne_one C
    exact mul_left_cancel₀ D (U.trans C.symm)
  · rw [←phase_add,add_neg_cancel];simp [phase]
theorem true_root_uniform(g G:ℝ)(H:|g|≤G)(L n:ℕ)(N:0<n)
    (L0:0<L)(T:4*π*(n:ℝ)/(L:ℝ)≤radius G)(U:2*bound G≤(L:ℝ)):
    ∃p:ℝ,0<p ∧ p≤4*π*(n:ℝ)/(L:ℝ) ∧ count g L p=2*π*(n:ℝ) ∧
      root g L p ∧ |(L:ℝ)*p-2*π*(n:ℝ)|≤(4*π*(n:ℝ)*bound G)/(L:ℝ):=by
  let b:=4*π*(n:ℝ)/(L:ℝ)
  have l:0<(L:ℝ):=by exact_mod_cast L0
  have n0:0<(n:ℝ):=by exact_mod_cast N
  have b0:0<b:=by unfold b;positivity
  have R:=radius_pos ((abs_nonneg _).trans H)
  have C:ContinuousOn (count g L) (Icc 0 b):=by
    unfold count
    exact (continuous_const.mul continuous_id).continuousOn.sub ((total_cont g G H).mono
      (fun p hp=>⟨by linarith [hp.1],hp.2.trans T⟩))
  have M:count g L 0=0:=by simp [count,zero_angle]
  have E:count g L b≥2*π*(n:ℝ):=by
    have V:|b|≤radius G:=by simpa only [abs_of_pos b0] using T
    have W:=total_bound g G b H V
    rw [abs_of_pos b0] at W
    have Y := (abs_le.mp W).2
    have W':(2*bound G)*b≤(L:ℝ)*b:=mul_le_mul_of_nonneg_right U b0.le
    have B:(L:ℝ)*b=4*π*(n:ℝ):=by unfold b;field_simp
    unfold count
    linarith
  obtain ⟨p,hp,X⟩:=intermediate_value_Icc b0.le C
    (show 2*π*(n:ℝ)∈Icc (count g L 0) (count g L b) from ⟨by rw [M];positivity,E⟩)
  have P:0<p:=by
    by_contra! K
    have Z:p=0:=le_antisymm K hp.1
    rw [Z,M] at X
    have J:0<2*π*(n:ℝ):=by positivity
    linarith
  have Q:p≤1:=hp.2.trans (T.trans (radius_le_one ((abs_nonneg _).trans H)))
  refine ⟨p,P,hp.2,X,full_cyclic_root g L n p P Q X,?_⟩
  have V:|p|≤radius G:=by rw [abs_of_pos P];exact hp.2.trans T
  have W:=total_bound g G p H V
  have B:(L:ℝ)*p-2*π*(n:ℝ)=scatteringAngle g p:=by unfold count at X;linarith
  rw [B]
  rw [abs_of_pos P] at W
  apply W.trans
  apply (mul_le_mul_of_nonneg_left hp.2 (bound_pos G).le).trans_eq
  unfold b
  ring
end AdS5CFT4.Perturbative.BetheFiniteG
#print axioms AdS5CFT4.Perturbative.BetheFiniteG.true_root_uniform
