import AdS5CFT4.Protected.UnequalFourPositionIBP

/-! The other three actual position-space D-function row recurrences
follow by permuting *the original bulk integrands*. This is not a
formal label swap of a Mellin coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

lemma dot_symm(d e z:ℝ)(u x y:E4):
 Derivative.dot d e z u x y=Derivative.dot e d z u y x:=by
 unfold Derivative.dot
 rw [show (∑ i:Fin 4,deriv (fun t=>Kraw d z (u+step i t) x) 0*
   deriv (fun t=>Kraw e z (u+step i t) y) 0)=
   (∑ i:Fin 4,deriv (fun t=>Kraw e z (u+step i t) y) 0*
   deriv (fun t=>Kraw d z (u+step i t) x) 0) by apply Finset.sum_congr rfl;intro;intro;ring]
 ring

def swapB(w:Weights):Vertex→Weights
 | .a=>⟨w.b,w.a,w.c,w.e,w.hb,w.ha,w.hc,w.he,by linarith [w.tsum]⟩
 | .b=>w
 | .c=>⟨w.a,w.c,w.b,w.e,w.ha,w.hc,w.hb,w.he,by linarith [w.tsum]⟩
 | .e=>⟨w.a,w.e,w.c,w.b,w.ha,w.he,w.hc,w.hb,by linarith [w.tsum]⟩
def swapPointB(v:Vertex)(a b c e:E4):E4×E4×E4×E4:=
 match v with
 | .a=>(b,a,c,e) | .b=>(a,b,c,e) | .c=>(a,c,b,e) | .e=>(a,e,c,b)

lemma swapB_D(w:Weights)(v:Vertex):(swapB w v).D=w.D:=by cases v <;>simp [swapB,Weights.D] <;>ring
lemma swapB_b(w:Weights)(v:Vertex):(swapB w v).b=v.weight w:=by cases v <;>rfl
lemma swap_separated(v:Vertex){a b c e:E4}(h:separated a b c e):
 let p:=swapPointB v a b c e
 separated p.1 p.2.1 p.2.2.1 p.2.2.2:=by
 obtain ⟨ab,ac,ae,bc,be,ce⟩:=h
 cases v <;>simp [swapPointB,separated,ab,ac,ae,bc,be,ce,Ne.symm ab,Ne.symm bc,Ne.symm be,Ne.symm ce]
lemma swap_density(w:Weights)(v:Vertex)(a b c e:E4)(P:Point 4):
 let p:=swapPointB v a b c e
 density (swapB w v) p.1 p.2.1 p.2.2.1 p.2.2.2 P=density w a b c e P:=by
 cases v <;>simp only [swapB,swapPointB,density] <;>ring

def swapEdgeB(v:Vertex):Fin 3→Edge
 | j=>match v with
  | .a=>![.ab,.ac,.ae] j | .b=>![.ab,.bc,.be] j
  | .c=>![.ac,.bc,.ce] j | .e=>![.ae,.ce,.be] j

lemma swap_derivatives(w:Weights)(v:Vertex)(a b c e:E4)(P:Point 4)(j:Fin 3):
 let p:=swapPointB v a b c e
 derivativeDensity (swapB w v) (Vertex.b.edges j) p.1 p.2.1 p.2.2.1 p.2.2.2 P=
 derivativeDensity w (swapEdgeB v j) a b c e P:=by
 cases v <;>fin_cases j <;>simp [swapB,swapPointB,swapEdgeB,Vertex.edges,
 derivativeDensity,otherLegs,pointPair,pairWeights]
 all_goals first | simp [dot_symm] | ring | rw [dot_symm] <;>ring
 all_goals tauto

theorem actual_position_row(w:Weights)(v:Vertex){a b c e:E4}(h:separated a b c e)
 (hL:Integrable (density w a b c e) (halfSpace 4))(hv:v.weight w<w.D):
 (∑j:Fin 3,∫P,derivativeDensity w (v.edges j) a b c e P ∂halfSpace 4)=
 -v.weight w*(v.weight w-4)*Dfun w a b c e:=by
 let p:=swapPointB v a b c e
 have L:Integrable (density (swapB w v) p.1 p.2.1 p.2.2.1 p.2.2.2) (halfSpace 4):=
  hL.congr (Eventually.of_forall fun P=>(swap_density w v a b c e P).symm)
 have B:(swapB w v).b<(swapB w v).D:=by rw [swapB_b,swapB_D];exact hv
 have H:(∑j:Fin 3,∫P,derivativeDensity (swapB w v) (Vertex.b.edges j) p.1 p.2.1 p.2.2.1 p.2.2.2 P ∂halfSpace 4)=- (swapB w v).b*((swapB w v).b-4)*Dfun (swapB w v) p.1 p.2.1 p.2.2.1 p.2.2.2:=by
  have K:=actual_position_row_b (swapB w v) (swap_separated v h) L B
  simp [Vertex.edges,Fin.sum_univ_succ] <;>linear_combination K
 have K(j:Fin 3)(P:Point 4):derivativeDensity (swapB w v) (Vertex.b.edges j) p.1 p.2.1 p.2.2.1 p.2.2.2 P=derivativeDensity w (swapEdgeB v j) a b c e P:=swap_derivatives w v a b c e P j
 simp_rw [K] at H
 have E:Dfun (swapB w v) p.1 p.2.1 p.2.2.1 p.2.2.2=Dfun w a b c e:=by
  unfold Dfun;exact integral_congr_ae (Eventually.of_forall (swap_density w v a b c e))
 rw [E,swapB_b] at H
 have J:(∑j:Fin 3,∫P,derivativeDensity w (swapEdgeB v j) a b c e P ∂halfSpace 4)=
   ∑j:Fin 3,∫P,derivativeDensity w (v.edges j) a b c e P ∂halfSpace 4:=by
  cases v <;>simp [swapEdgeB,Vertex.edges,Fin.sum_univ_succ] <;>ring
 exact J.symm.trans H

#print axioms swap_derivatives
#print axioms actual_position_row
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
