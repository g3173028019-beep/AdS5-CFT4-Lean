import AdS5CFT4.Localization.RectangleMidpointIntegral
import AdS5CFT4.Localization.RectangleMidpointJets
import AdS5CFT4.Localization.RectangleMidpointResidueJet
import AdS5CFT4.Localization.RectangleRankAlgebra
import AdS5CFT4.Localization.RectangleMidpoint
/-! Actual collision-safe real-line representation of arbitrary mixed
ordered rectangular color residues, conditional only on the original
supplied orbit formula. The extra marked correction is an independent
true derivative in the contour midpoint width, not a missing double
pole treated as simple. -/
noncomputable section
open Real Complex Finset MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.RectangleMidpoint
open InstantonRectangle RectangleRank
theorem measured_derivative_match{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(U:Function.Injective a):
    (∫x:ℝ,productJet A B a x)=2*Real.pi*∑i:Fin N,(upperJet A B a i).re:=by
  have J:HasDerivAt (fun t:ℝ↦2*Real.pi*∑i:Fin N,((-(B:ℂ)/(2*(t:ℂ)))*upperProduct t B a i).re)
      (2*Real.pi*∑i:Fin N,(upperJet A B a i).re) A:=
    (HasDerivAt.fun_sum (u:=univ) (fun i _↦actual_real_upper_jet A0 B a U i)).const_mul _
  have T:(fun t↦∫x:ℝ,productKernel t B a x)=ᶠ[𝓝 A]
      (fun t:ℝ↦2*Real.pi*∑i:Fin N,((-(B:ℂ)/(2*(t:ℂ)))*upperProduct t B a i).re):=by
    filter_upwards [eventually_gt_nhds A0] with t T
    exact simple_integral T B a U
  exact (actual_measured_jet A0 B a).unique (J.congr_of_eventuallyEq T)
theorem termEdge_actual {p q:ℝ}(P:0<p)(Q:0<q){d:ℝ}(D:d≠0):
    termEdge (width p q) (strength p q) d=edge p q ((d:ℂ)+I):=by
  have D':(d:ℂ)≠0:=by exact_mod_cast D
  have S:((d:ℂ)+I*((p:ℂ)+q))≠0:=by
    intro H;have E:=congrArg Complex.re H;simp [mul_re] at E;exact D E
  rw [edge_at_shift _ _ _ D' S]
  unfold termEdge width strength
  push_cast
  ring
theorem product_actual{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(U:Function.Injective a)
    (i:Fin N)(s:Finset (Fin N))(H:∀j∈s,j≠i):
    (∏j∈s,termEdge (width p q) (strength p q) (a i-a j))=
      edgeProd p q a i s I:=by
  unfold edgeProd
  apply prod_congr rfl;intro j J
  rw [termEdge_actual P Q (sub_ne_zero.mpr (U.ne (Ne.symm (H j J))))]
  unfold shifted
  ring_nf
theorem jet_actual{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(U:Function.Injective a)(i:Fin N):
    upperJet (width p q) (strength p q) a i=
      ((strength p q:ℝ):ℂ)/(2*((width p q:ℝ):ℂ)^2)*edgeProd p q a i (univ.erase i) I-
      I*((strength p q:ℝ):ℂ)^2/((width p q:ℝ):ℂ)*correctionSum p q a i (univ.erase i) I:=by
  unfold upperJet upperProduct
  rw [product_actual P Q a U i _ (fun j J↦(mem_erase.mp J).1)]
  apply congrArg (fun z:ℂ↦(strength p q:ℂ)/(2*(width p q:ℂ)^2)*edgeProd p q a i (univ.erase i) I-I*(strength p q:ℂ)^2/(width p q:ℂ)*z)
  unfold correctionSum
  apply sum_congr rfl;intro j J
  rw [product_actual P Q a U i _ (fun k K↦(mem_erase.mp (mem_of_mem_erase K)).1)]
  have E:1/(((a i-a j:ℝ):ℂ)*(((a i-a j:ℝ):ℂ)+2*I*(width p q:ℂ))^2)=simple p q (shifted a i j I):=by
    unfold simple shifted width
    push_cast
    ring_nf
  rw [E]
theorem algebraic_binding{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(U:Function.Injective a)(i:Fin N):
    coeff p q*(-(strength p q:ℂ)/(2*(width p q:ℂ))*upperProduct (width p q) (strength p q) a i)+
        (corr p q/(2*(strength p q:ℂ)))*upperJet (width p q) (strength p q) a i=
      residueRank p q a i:=by
  rw [jet_actual P Q a U i]
  unfold upperProduct
  rw [product_actual P Q a U i _ (fun j J↦(mem_erase.mp J).1)]
  have P':(p:ℂ)≠0:=by exact_mod_cast P.ne'
  have Q':(q:ℂ)≠0:=by exact_mod_cast Q.ne'
  have S:((p:ℂ)+q)≠0:=by exact_mod_cast (add_pos P Q).ne'
  rw [actual_readout _ _ P' Q' S]
  unfold coeff corr width strength
  push_cast
  field_simp [P',Q',S] <;>ring
def smoothReadout{N:ℕ}(p q:ℝ)(a:Fin N→ℝ):ℝ:=
  ((coeff p q).re*(∫x:ℝ,productKernel (width p q) (strength p q) a x)+
    (corr p q/(2*(strength p q:ℂ))).re*(∫x:ℝ,productJet (width p q) (strength p q) a x))/(2*Real.pi)
theorem true_conditional_orbit{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(a:Fin N→ℝ)(U:Function.Injective a):
    smoothReadout p q a=(∑i:Fin N,residueRank p q a i).re:=by
  unfold smoothReadout
  rw [simple_integral (width_pos P Q) _ a U,measured_derivative_match (width_pos P Q) _ a U]
  rw [Complex.re_sum,show (∑i:Fin N,(residueRank p q a i).re)=
      ∑i:Fin N,(coeff p q*(-(strength p q:ℂ)/(2*(width p q:ℂ))*upperProduct (width p q) (strength p q) a i)+
        (corr p q/(2*(strength p q:ℂ)))*upperJet (width p q) (strength p q) a i).re by
    apply sum_congr rfl;intro i _;rw [algebraic_binding P Q a U i]]
  have C:(coeff p q).im=0:=by unfold coeff;simp [Complex.div_im,pow_two,Complex.mul_re,Complex.mul_im]
  have D:(corr p q/(2*(strength p q:ℂ))).im=0:=by
    unfold corr strength
    simp [Complex.div_im,pow_two,Complex.mul_re,Complex.mul_im]
  simp_rw [Complex.add_re,Complex.mul_re,C,D,zero_mul,sub_zero,Finset.sum_add_distrib,←mul_sum]
  field_simp [pi_ne_zero] <;>ring
#print axioms true_conditional_orbit
end AdS5CFT4.Localization.RectangleMidpoint
