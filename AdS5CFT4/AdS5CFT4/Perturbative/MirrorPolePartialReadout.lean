import AdS5CFT4.Perturbative.MirrorPolePartialExistence
import AdS5CFT4.Perturbative.MirrorPoleFinitePeriod
/-! Evaluation of the genuine polynomial expansion at nonsingular
complex arguments and measured real-axis period, with common cutoffs
for the simple-pole atoms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Polynomial Complex Finset MeasureTheory
set_option backward.isDefEq.respectTransparency false
theorem poleDen_eval(s:Finset ℂ)(n:ℂ→ℕ)(z:ℂ):
    (poleDen s n).eval z=∏p∈s,(z-p)^n p:=by
  rw [poleDen,eval_prod]
  apply prod_congr rfl
  intro p _
  simp [lin]
theorem poleDen_nonzero(s:Finset ℂ)(n:ℂ→ℕ){z:ℂ}(Z:∀p∈s,z≠p):
    (poleDen s n).eval z≠0:=by
  rw [poleDen_eval]
  exact prod_ne_zero_iff.mpr (fun p P=>pow_ne_zero _ (sub_ne_zero.mpr (Z p P)))
theorem literal_power_atom(s:Finset ℂ)(n:ℂ→ℕ){p:ℂ}(P:p∈s)(j:Fin (n p))
    (c:ℂ){z:ℂ}(Z:∀q∈s,z≠q):
    (C c*lin p^j.val*poleDen (s.erase p) n).eval z/(poleDen s n).eval z=
      c/(z-p)^(n p-j.val):=by
  have E: (poleDen s n).eval z=(z-p)^n p*(poleDen (s.erase p) n).eval z:=by
    rw [poleDen_eval,poleDen_eval,←mul_prod_erase s (fun q=>(z-q)^n q) P]
  have A:=poleDen_nonzero (s.erase p) n (fun q Q=>Z q (mem_of_mem_erase Q))
  have B:=sub_ne_zero.mpr (Z p P)
  rw [eval_mul,eval_mul,eval_C,eval_pow,lin,eval_sub,eval_X,eval_C,E]
  have T:(z-p)^n p=(z-p)^j.val*(z-p)^(n p-j.val):=by
    rw [←pow_add]
    congr 1
    omega
  rw [T]
  field_simp [A,B]

theorem partial_eval(s:Finset ℂ)(n:ℂ→ℕ)(f:Polynomial ℂ)(c:(p:ℂ)→Fin (n p)→ℂ)
    (F:f=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n)
    {z:ℂ}(Z:∀p∈s,z≠p):
    f.eval z/(poleDen s n).eval z=∑p∈s,∑j:Fin (n p),c p j/(z-p)^(n p-j.val):=by
  rw [F]
  change (evalRingHom z) (∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n)/_= _
  rw [map_sum,sum_div]
  apply sum_congr rfl
  intro p P
  rw [map_sum,sum_div]
  apply sum_congr rfl
  intro j _
  exact literal_power_atom s n P j (c p j) Z

theorem real_nonpole(s:Finset ℂ)(B:∀p∈s,p.im≠0)(x:ℝ):
    ∀p∈s,(x:ℂ)≠p:=by
  intro p P E
  have T:=congrArg Complex.im E
  exact B p P (by simpa using T.symm)

theorem atom_readout(p:ℂ)(n:ℕ)(h:0<n)(c:ℂ)(x:ℝ):
    c/((x:ℂ)-p)^n=term p.re p.im (n-1) c x:=by
  unfold term atom
  have E:(p.re:ℂ)+(p.im:ℂ)*I=p:=Complex.re_add_im p
  rw [show (n-1)+1=n by omega]
  have W:((x:ℂ)-p.re-(p.im:ℂ)*I)=(x:ℂ)-p:=by linear_combination -E
  rw [W,inv_pow,div_eq_mul_inv]

theorem partial_period(s:Finset ℂ)(n:ℂ→ℕ)(f:Polynomial ℂ)
    (c:(p:ℂ)→Fin (n p)→ℂ)
    (F:f=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n)
    (B:∀p∈s,p.im≠0)(L:Integrable (fun x:ℝ=>f.eval (x:ℂ)/(poleDen s n).eval (x:ℂ))):
    (∫x:ℝ,f.eval (x:ℂ)/(poleDen s n).eval (x:ℂ))=
      ∑p∈s,∑j:Fin (n p),period p.im (n p-j.val-1) (c p j):=by
  classical
  let U:=s.sigma (fun p=>(Finset.univ : Finset (Fin (n p))))
  have M:=actual_L1_kernel_period U
    (fun k=>k.1.re) (fun k=>k.1.im) (fun k=>n k.1-k.2.val-1)
    (fun k=>c k.1 k.2) (fun k K=>B k.1 (Finset.mem_sigma.mp K).1)
    (fun x:ℝ=>f.eval (x:ℂ)/(poleDen s n).eval (x:ℂ)) L
    (fun x=>by
      rw [partial_eval s n f c F (real_nonpole s B x),Finset.sum_sigma']
      apply sum_congr rfl
      intro p P
      exact atom_readout p.1 (n p.1-p.2.val) (by omega) (c p.1 p.2) x)
  simpa only [U,Finset.sum_sigma] using M
end AdS5CFT4.Perturbative.MirrorPolePeriod
#print axioms AdS5CFT4.Perturbative.MirrorPolePeriod.partial_period
