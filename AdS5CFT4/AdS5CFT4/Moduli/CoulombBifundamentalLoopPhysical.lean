import AdS5CFT4.Moduli.CoulombBifundamentalLoopSpectrum
import AdS5CFT4.Moduli.CoulombMultiPhotonQuartic
/-! Physical one-plane constant magnetic weak Gaussian W
determinant between two separated, positive-rank stacks.
The central common mass and the same spin/ghost proper-time
input as the verified single complex root are retained; the
actual colour operator has been diagonalized independently.
This is not a general varying non-Abelian heat kernel. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.LoopColor
open Matrix Complex Real Filter Set Finset
open scoped Matrix Topology BigOperators

def physicalLoop {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)(mass t:ℝ):ℝ:=
    ∑ij:Pair N M,Schwinger.singleRoot mass (t*(ha.eigenvalues ij.1-hb.eigenvalues ij.2))

private theorem finite_lim {ι:Type*}(s:Finset ι)(f:ι→ℝ→ℝ)(v:ι→ℝ)
    (T:∀j∈s,Tendsto (f j) (𝓝[≠](0:ℝ)) (𝓝 (v j))):
    Tendsto (fun t=>∑j∈s,f j t) (𝓝[≠]0) (𝓝 (∑j∈s,v j)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s h ih=>
    simp only [sum_insert h]
    exact (T i (mem_insert_self _ _)).add (ih fun j hj=>T j (mem_insert_of_mem hj))

theorem actual_weak_colour_quartic {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)
    {mass:ℝ}(mp:0<mass):
    Tendsto (fun t=>physicalLoop ha hb mass t/t^4) (𝓝[≠] 0)
      (𝓝 (((adjOp A B)^4).trace.re/(16*π^2*mass^4))):=by
  let b:=fun ij:Pair N M=>ha.eigenvalues ij.1-hb.eigenvalues ij.2
  have L:=finite_lim (univ:Finset (Pair N M)) (fun j t=>Schwinger.singleRoot mass (t*b j)/t^4)
    (fun j=>b j^4/(16*π^2*mass^4)) (fun j hj=>MultiPhoton.scaled_root_quartic mp (b j))
  have E:(∑ij:Pair N M,b ij^4)=((adjOp A B)^4).trace.re:=by
    rw [actual_W_operator_trace_pow A B ha hb 4]
    simp only [b,Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re]
  rw [←sum_div,E] at L
  simpa [physicalLoop,b,sum_div] using L

theorem hermitian_trace_pow {N:ℕ}(A:Mat N)(ha:A.IsHermitian)(n:ℕ):
    (A^n).trace=∑i:Fin N,(ha.eigenvalues i:ℂ)^n:=by
  let U:=ha.eigenvectorUnitary
  let v:Fin N→ℂ:=Complex.ofReal ∘ ha.eigenvalues
  have E:A=Unitary.conjStarAlgAut ℂ (Mat N) U (diagonal v):=ha.spectral_theorem
  have P:A^n=(U:Mat N)*(diagonal v)^n*star (U:Mat N):=by
    rw [E,←map_pow,Unitary.conjStarAlgAut_apply]
  rw [P,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self U,Matrix.one_mul,Matrix.diagonal_pow]
  simp [Matrix.trace,Matrix.diag,v,Function.comp_def]

theorem hermitian_trace_square_im {N:ℕ}(A:Mat N)(ha:A.IsHermitian):((A^2).trace).im=0:=by
  rw [hermitian_trace_pow A ha 2]
  simp [←Complex.ofReal_pow,Complex.im_sum]

theorem hermitian_trace_square_pos {N:ℕ}(A:Mat N)(ha:A.IsHermitian)(hn:A≠0):
    0<(A^2).trace.re:=by
  rw [hermitian_trace_pow A ha 2]
  simp only [←Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]
  have E:∃i:Fin N,ha.eigenvalues i≠0:=by
    by_contra! H
    apply hn
    rw [ha.spectral_theorem,Unitary.conjStarAlgAut_apply]
    have D:(RCLike.ofReal ∘ ha.eigenvalues:Fin N→ℂ)=(0:Fin N→ℂ):=by funext i;simp [Function.comp_def,H]
    rw [D,show (0:Fin N→ℂ)=(fun _=>0) from rfl,diagonal_zero,mul_zero,zero_mul]
  obtain ⟨i,hi⟩:=E
  exact sum_pos' (fun _ _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem mixed_weak_quartic {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)
    (a:A.trace=0)(b:B.trace=0){mass:ℝ}(mp:0<mass):
    Tendsto (fun t=>(physicalLoop ha hb mass t-
      physicalLoop ha (Matrix.isHermitian_zero : (0:Mat M).IsHermitian) mass t-
      physicalLoop (Matrix.isHermitian_zero : (0:Mat N).IsHermitian) hb mass t)/t^4)
      (𝓝[≠]0) (𝓝 (6*(A^2).trace.re*(B^2).trace.re/(16*π^2*mass^4))):=by
  have L:=((actual_weak_colour_quartic ha hb mp).sub
    (actual_weak_colour_quartic ha (Matrix.isHermitian_zero : (0:Mat M).IsHermitian) mp)).sub
    (actual_weak_colour_quartic (Matrix.isHermitian_zero : (0:Mat N).IsHermitian) hb mp)
  have E:=congrArg Complex.re (actual_traceless_mixed_quartic A B a b)
  simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,
    sub_zero,Complex.im_ofNat,Complex.mul_im,zero_add] at E
  rw [hermitian_trace_square_im A ha,hermitian_trace_square_im B hb] at E
  norm_num at E
  have EE:((adjOp A B)^4).trace.re/(16*π^2*mass^4)-
      ((adjOp A (0:Mat M))^4).trace.re/(16*π^2*mass^4)-
      ((adjOp (0:Mat N) B)^4).trace.re/(16*π^2*mass^4)=
      6*(A^2).trace.re*(B^2).trace.re/(16*π^2*mass^4):=by
    rw [←sub_div,←sub_div,E]
  rw [EE] at L
  simpa only [sub_div] using L

#print axioms actual_weak_colour_quartic
#print axioms hermitian_trace_square_pos
#print axioms mixed_weak_quartic
end AdS5CFT4.Moduli.CoulombBlock.LoopColor
