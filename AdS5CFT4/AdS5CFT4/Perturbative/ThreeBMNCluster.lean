import AdS5CFT4.Perturbative.ThreeBMNFinite
import AdS5CFT4.Perturbative.ThreeMagnonParity

/-! # The separated-mode Bethe trace is genuinely nonzero on traceless four-color fields

The three-cycle X and diagonal Z=(1,0,0,−1) isolate the three cyclic placements
of three successive impurities. Their wave coefficients agree by actual
periodicity and total momentum one. After removing the three contact zeros,
the measured coefficient tends to six times a nonzero Vandermonde. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon.BMN3
open Complex Filter Matrix
open scoped Topology BigOperators
set_option linter.unusedSimpArgs false

def peakR (J : ℕ) : Config J := ⟨J,0,0,by simp⟩
def peakS (J : ℕ) : Config J := ⟨0,J,0,by simp⟩
def peakT (J : ℕ) : Config J := ⟨0,0,J,by simp⟩

theorem peak_ifs {J : ℕ} (p : Config J) : (p=peakR J ↔ p.s=0∧p.t=0) ∧
    (p=peakS J ↔ p.r=0∧p.t=0) ∧ (p=peakT J ↔ p.r=0∧p.s=0) := by
  have h:=p.total
  refine ⟨⟨fun e=>by rw [e];exact ⟨rfl,rfl⟩,fun ⟨a,b⟩=>?_⟩,
    ⟨fun e=>by rw [e];exact ⟨rfl,rfl⟩,fun ⟨a,b⟩=>?_⟩,
    ⟨fun e=>by rw [e];exact ⟨rfl,rfl⟩,fun ⟨a,b⟩=>?_⟩⟩ <;> ext <;> simp [peakR,peakS,peakT] <;> omega

theorem probe_trace {J : ℕ} (p : Config J) :
    readAt shiftX (diagZ 1 0 0) (traceOf p)=
    (if p=peakR J then 1 else 0)+(if p=peakS J then 1 else 0)+(if p=peakT J then 1 else 0) := by
  obtain ⟨r,s,t⟩:=peak_ifs p
  simp only [traceOf,probe_three,r,s,t]
  by_cases a : p.r=0 <;> by_cases b : p.s=0 <;> by_cases c : p.t=0 <;> simp [a,b,c]

theorem measure_cluster (n : ℕ) (p : P) (H : solution n p) :
    readAt shiftX (diagZ 1 0 0)
      (actualBethe (n+1) (root n p.1) (root n p.2) (root n (third p)))=
      3*wave (root n p.1) (root n p.2) (root n (third p)) 0 1 2 := by
  let a:=root n p.1
  let b:=root n p.2
  let c:=root n (third p)
  have A : a≠0:=Complex.exp_ne_zero _
  have B : b≠0:=Complex.exp_ne_zero _
  have C : c≠0:=Complex.exp_ne_zero _
  have per:=wave_periodic (n+4) a b c A B C H.1 H.2.1 H.2.2
  have sh:=invariant_under_shift a b c A B C (level_root n p)
  have r : wave a b c 0 ((n:ℤ)+2) ((n:ℤ)+3)=wave a b c 0 1 2 := by
    have q:=per 0 ((n:ℤ)+2) ((n:ℤ)+3)
    have d:=sh 0 1 2 ((n:ℤ)+2)
    rw [←q]
    convert d using 2 <;> push_cast <;> ring
  have s : wave a b c 0 1 ((n:ℤ)+3)=wave a b c 0 1 2 := by
    have q:=per (-1) 0 1
    have d:=sh (-1) 0 1 1
    norm_num at d
    convert q.trans d.symm using 2 <;> push_cast <;> ring
  change readAt _ _ (actualBethe (n+1) a b c)=3*_
  rw [actualBethe,map_sum]
  simp only [map_mul,probe_trace,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp only [readAt,MvPolynomial.eval_C,amplitude,peakR,peakS,peakT,gapWave,sample]
  push_cast
  ring_nf at r s ⊢
  rw [r,s]
  change _ = wave a b c 0 1 2 * 3
  ring

def regTerm (h a b c : ℂ) := reg h a b*reg h a c*reg h b c*Complex.exp (h*b)*(Complex.exp (h*c))^2
def altReg (h : ℂ) (p : P) :=
  let a:=p.1
  let b:=p.2
  let c:=third p
  regTerm h a b c-regTerm h b a c-regTerm h a c b+regTerm h c a b+regTerm h b c a-regTerm h c b a

theorem remove_contact_zeros (n : ℕ) (p : P) :
    wave (root n p.1) (root n p.2) (root n (third p)) 0 1 2=
    step n^3*altReg (step n) p := by
  simp only [wave,alt,mono,B,root,zpow_zero,zpow_one,zpow_ofNat,clear_contact,altReg,regTerm]
  ring

theorem alt_zero (p : P) :
    altReg 0 p=6*(p.2-p.1)*(third p-p.1)*(third p-p.2) := by
  simp [altReg,regTerm]
  ring

@[fun_prop] theorem continuous_rel : Continuous expRel :=
  continuous_iff_continuousAt.mpr fun z=>(rel_smooth z).continuousAt

theorem cluster_nonzero {f : ℕ→P} {p : P} (hp : separated p) (H : Tendsto f atTop (𝓝 p))
    (Q : ∀ᶠ n in atTop, solution n (f n)) : ∀ᶠ n in atTop,
      readAt shiftX (diagZ 1 0 0) (actualBethe (n+1) (root n (f n).1)
        (root n (f n).2) (root n (third (f n))))≠0 := by
  have A : Continuous fun q : Domain=>altReg q.1 q.2 := by unfold altReg regTerm reg third;dsimp;fun_prop
  have L:=A.continuousAt.tendsto.comp (step_lim.prodMk_nhds H)
  have nz : altReg 0 p≠0 := by rw [alt_zero];exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp.1.symm)) (sub_ne_zero.mpr hp.2.2)) (sub_ne_zero.mpr hp.2.1.symm)
  filter_upwards [L.eventually_ne nz,Q] with n v q
  rw [measure_cluster n _ q,remove_contact_zeros]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ (step_ne n)) v)

end AdS5CFT4.Perturbative.ThreeMagnon.BMN3
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.BMN3.cluster_nonzero
