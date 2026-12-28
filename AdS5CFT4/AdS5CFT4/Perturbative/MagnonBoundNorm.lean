import AdS5CFT4.Perturbative.MagnonBoundSpectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Relative Hilbert-space normalization of the bound magnon

The centre of mass is a Bloch wave, not square summable on ℤ. After
fixing its first occupied site, sum the actual squared amplitude over
all vacancy tuples. The resulting product converges also when one
factor vanishes at the antipodal momentum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open scoped BigOperators
open Complex Real
set_option linter.unusedSimpArgs false

theorem chord (z : ℂ) (Z : normSq z=1) (u : ℝ) :
    normSq (z+(u:ℂ)*(1-z))=1-u*(1-u)*normSq (1-z):=by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at Z ⊢
  linear_combination (1-u)*Z

theorem weight_norm (n : ℕ) (p : ℝ) (j : ℕ) :
    normSq (weight n (phase p) j)=
      1-((j:ℝ)/((n:ℝ)+1))*(1-(j:ℝ)/((n:ℝ)+1))*(4*Real.sin (p/2)^2):=by
  have Z : normSq (phase p)=1:=by rw [Complex.normSq_eq_norm_sq,phase,Complex.norm_exp_ofReal_mul_I];norm_num
  have E := chord (phase p) Z ((j:ℝ)/((n:ℝ)+1))
  have T:=charge_norm 1 p;simp only [charge,Complex.ofReal_one,one_mul,one_pow,mul_one] at T
  rw [T] at E
  push_cast at E;exact E

theorem strict_decay {p : ℝ} (P : 0<p) (Q : p<2*Real.pi) {n} (i : Fin n) :
    normSq (weight n (phase p) (i.val+1))<1:=by
  have R : 0<(n:ℝ)+1:=by positivity
  have L : 0<((i.val+1:ℕ):ℝ)/((n:ℝ)+1):=by positivity
  have U : ((i.val+1:ℕ):ℝ)/((n:ℝ)+1)<1:=by apply (div_lt_one R).2;exact_mod_cast (show i.val+1<n+1 by omega)
  have S:=Real.sin_pos_of_pos_of_lt_pi (show 0<p/2 by linarith) (show p/2<Real.pi by linarith)
  rw [weight_norm];exact sub_lt_self _ (mul_pos (mul_pos L (sub_pos.2 U)) (by positivity))

theorem relative_geometric {n : ℕ} (q : Fin n→ℝ) (P : ∀i,0≤q i) (Q : ∀i,q i<1) :
    HasSum (fun r : Fin n→ℕ=>∏i,q i^r i) (∏i,(1-q i)⁻¹):=by
  induction n with
  | zero=>simpa using (hasSum_fintype (fun _ : Fin 0→ℕ=>(1:ℝ)))
  | succ n ih=>
    have A:=hasSum_geometric_of_lt_one (P 0) (Q 0)
    have B:=ih (fun i=>q i.succ) (fun i=>P _) (fun i=>Q _)
    let f : ℕ→ℝ:=fun k=>(q 0)^k
    let g : (Fin n→ℕ)→ℝ:=fun r=>∏i,q i.succ^r i
    have S : Summable (fun x : ℕ×(Fin n→ℕ)=>f x.1*g x.2):=
      (A.summable : Summable f).mul_of_nonneg (B.summable : Summable g)
        (fun k=>pow_nonneg (P 0) k) (fun r=>Finset.prod_nonneg (fun i _=>pow_nonneg (P i.succ) (r i)))
    have C := (A : HasSum f _).mul (B : HasSum g _) S
    rw [Fin.prod_univ_succ]
    apply ((Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)).hasSum_iff).mp
    simpa only [Function.comp_def,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,f,g] using C

theorem normalizable {p : ℝ} (P : 0<p) (Q : p<2*Real.pi) (n : ℕ) (x : ℤ) :
    HasSum (fun r : Fin n→ℕ=>normSq (psi (phase p) ⟨x,r⟩))
      (∏i : Fin n,(1-normSq (weight n (phase p) (i.val+1)))⁻¹):=by
  have Z : normSq (phase p)=1:=by rw [Complex.normSq_eq_norm_sq,phase,Complex.norm_exp_ofReal_mul_I];norm_num
  have A:=relative_geometric (fun i : Fin n=>normSq (weight n (phase p) (i.val+1)))
    (fun _=>normSq_nonneg _) (fun _=>strict_decay P Q _)
  simpa only [psi,map_mul,map_prod,map_pow,map_zpow₀,Z,one_zpow,one_mul] using A

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.normalizable
