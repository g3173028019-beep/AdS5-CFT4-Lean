import AdS5CFT4.Protected.UnequalMixedTransform

/-! Genuine arbitrary-weight derivative D vertex and its measured
Mellin row sum. This directly checks the integration-by-parts
identity in the common real contact strip, without neglecting
boundary terms or assuming a four-point Ward amplitude. The
position-space IBP (or Mellin uniqueness theorem) is a separate
question; this file proves the transformed identity. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter Mellin

def pairWeights(w:Weights):Edge→ℝ×ℝ
 | .ab=>(w.a,w.b)|.ac=>(w.a,w.c)|.ae=>(w.a,w.e)
 | .bc=>(w.b,w.c)|.be=>(w.b,w.e)|.ce=>(w.c,w.e)
def edgeWeight(w:Weights)(i:Edge):ℝ:=(pairWeights w i).1*(pairWeights w i).2
lemma edgeWeight_pos(w:Weights)(i:Edge):0<edgeWeight w i:=by
 cases i
 · exact mul_pos w.ha w.hb
 · exact mul_pos w.ha w.hc
 · exact mul_pos w.ha w.he
 · exact mul_pos w.hb w.hc
 · exact mul_pos w.hb w.he
 · exact mul_pos w.hc w.he

def otherLegs(w:Weights)(i:Edge)(a b c e:E4)(X:Point 4):ℝ:=
 match i with
 | .ab=>Kraw w.c X.1 X.2 c*Kraw w.e X.1 X.2 e
 | .ac=>Kraw w.b X.1 X.2 b*Kraw w.e X.1 X.2 e
 | .ae=>Kraw w.b X.1 X.2 b*Kraw w.c X.1 X.2 c
 | .bc=>Kraw w.a X.1 X.2 a*Kraw w.e X.1 X.2 e
 | .be=>Kraw w.a X.1 X.2 a*Kraw w.c X.1 X.2 c
 | .ce=>Kraw w.a X.1 X.2 a*Kraw w.b X.1 X.2 b
def derivativeDensity(w:Weights)(i:Edge)(a b c e:E4)(X:Point 4):ℝ:=
 X.1^(-(5:ℝ))*otherLegs w i a b c e X*
 Derivative.dot (pairWeights w i).1 (pairWeights w i).2 X.1 X.2 (pointPair i a b c e).1 (pointPair i a b c e).2

theorem actual_derivative_density(w:Weights)(i:Edge){a b c e:E4}(h:separated a b c e){X:Point 4}(hz:0<X.1):
 derivativeDensity w i a b c e X=edgeWeight w i*(density w a b c e X-2*markedDensity w i a b c e X):=by
 unfold derivativeDensity
 rw [Derivative.dot_identity hz,actual_raised_density w i h hz,edgeDist_read i h]
 cases i <;>simp [otherLegs,edgeWeight,pairWeights,pointPair,density,raised,Edge.incA,Edge.incB,Edge.incC,Edge.incE] <;>ring

def derivativeProfile(w:Weights)(i:Edge)(U V:ℝ):ℝ:=
 edgeWeight w i*(amplitudeScale w*profile w U V-2*amplitudeScale (raised w i)*markedProfile w i U V)
theorem actual_derivative_position(w:Weights)(i:Edge){a b c e:E4}(h:separated a b c e)(hL:Integrable (density w a b c e) (halfSpace 4)):
 let s:=orderedSix h
 Integrable (derivativeDensity w i a b c e) (halfSpace 4) ∧
 (∫X,derivativeDensity w i a b c e X ∂halfSpace 4)=externalScale w s*derivativeProfile w i s.crossU s.crossV:=by
 dsimp only
 have A:Integrable (fun X=>2*markedDensity w i a b c e X) (halfSpace 4):=(actual_mark_L1 w i a b c e hL).const_mul _
 have E:∀ᵐ X:Point 4 ∂halfSpace 4,derivativeDensity w i a b c e X=edgeWeight w i*(density w a b c e X-2*markedDensity w i a b c e X):=
  Derivative.positive_height.mono (fun _ hz=>actual_derivative_density w i h hz)
 constructor
 · exact ((hL.sub A).const_mul _).congr (E.mono fun _ eq=>eq.symm)
 · rw [integral_congr_ae E,integral_const_mul,integral_sub hL A,integral_const_mul]
   change edgeWeight w i*(Dfun w a b c e-2*_)=_
   rw [actual_unequal_profile w h hL,actual_marked_integral w i h hL]
   unfold derivativeProfile;ring

lemma actual_derivative_coeff(w:Weights)(i:Edge):
 edgeWeight w i*mellinConstant (raised w i)=(w.D-2)*mellinConstant w:=by
 have HD:0<w.D-2:=by linarith [w.hD]
 unfold mellinConstant
 rw [raised_D,show w.D+1-2=(w.D-2)+1 by ring,Gamma_add_one HD.ne']
 have A:=Gamma_pos_of_pos w.ha;have B:=Gamma_pos_of_pos w.hb
 have C:=Gamma_pos_of_pos w.hc;have E:=Gamma_pos_of_pos w.he
 cases i <;>simp only [edgeWeight,pairWeights,Weights.gammaNorm,raised,Edge.incA,Edge.incB,Edge.incC,Edge.incE,add_zero,Gamma_add_one w.ha.ne',Gamma_add_one w.hb.ne',Gamma_add_one w.hc.ne',Gamma_add_one w.he.ne'] <;>
 field_simp [w.ha.ne',w.hb.ne',w.hc.ne',w.he.ne',A.ne',B.ne',C.ne',E.ne'] <;>ring
def derivativePoly(b:RealStrip)(i:Edge):ℝ:=edgeWeight b.w i-2*(b.w.D-2)*delta b i

theorem actual_derivative_transform(b:RealStrip)(i:Edge):
 Integrable (Mixed.weighted b (derivativeProfile b.w i)) pairs ∧
 (∫uv,Mixed.weighted b (derivativeProfile b.w i) uv ∂pairs)=mellinConstant b.w*gammaSix b*derivativePoly b i:=by
 let A:=fun uv=>amplitudeScale b.w*Mixed.weighted b (profile b.w) uv
 let B:=fun uv=>2*amplitudeScale (raised b.w i)*Mixed.weighted b (markedProfile b.w i) uv
 have hA:Integrable A pairs:=(Mixed.weighted_profile_L1 b).const_mul _
 have hB:Integrable B pairs:=(Mixed.weighted_mark_L1 b i).const_mul _
 have E(uv:Pair):Mixed.weighted b (derivativeProfile b.w i) uv=edgeWeight b.w i*(A uv-B uv):=by unfold A B Mixed.weighted derivativeProfile;ring
 constructor
 · exact ((hA.sub hB).const_mul _).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_const_mul,integral_sub hA hB]
   unfold A B;rw [integral_const_mul,integral_const_mul]
   change edgeWeight b.w i*(amplitudeScale b.w*transform b-2*amplitudeScale (raised b.w i)*markedTransform b i)=_
   rw [actual_unequal_mellin_coefficient]
   rw [mul_assoc (2:ℝ),actual_marked_mellin_coefficient]
   unfold derivativePoly
   linear_combination (-2*gammaSix b*delta b i)*actual_derivative_coeff b.w i

inductive Vertex | a | b | c | e deriving DecidableEq
namespace Vertex
def weight(w:Weights):Vertex→ℝ|.a=>w.a|.b=>w.b|.c=>w.c|.e=>w.e
def edges:Vertex→Fin 3→Edge
 | .a=>![.ab,.ac,.ae] | .b=>![.ab,.bc,.be] | .c=>![.ac,.bc,.ce] | .e=>![.ae,.be,.ce]
lemma row_weight(v:Vertex)(w:Weights):(∑j:Fin 3,edgeWeight w (v.edges j))=v.weight w*(2*w.D-v.weight w):=by
 cases v <;>simp [edges,weight,edgeWeight,pairWeights,Fin.sum_univ_succ,Weights.D] <;>ring
lemma row_delta(v:Vertex)(b:RealStrip):(∑j:Fin 3,delta b (v.edges j))=v.weight b.w:=by
 have ⟨A,B,C,D⟩:=actual_slot_rows b
 cases v <;>simp [edges,weight,delta,Fin.sum_univ_succ] <;>linarith
theorem actual_row_poly(v:Vertex)(b:RealStrip):
 (∑j:Fin 3,derivativePoly b (v.edges j))= -(v.weight b.w)*(v.weight b.w-4):=by
 unfold derivativePoly
 rw [Finset.sum_sub_distrib,←Finset.mul_sum,row_weight,row_delta];ring

def rowProfile(v:Vertex)(w:Weights)(U V:ℝ):ℝ:=∑j:Fin 3,derivativeProfile w (v.edges j) U V
theorem actual_row_transform(v:Vertex)(b:RealStrip):
 Integrable (Mixed.weighted b (rowProfile v b.w)) pairs ∧
 (∫uv,Mixed.weighted b (rowProfile v b.w) uv ∂pairs)=
 -(v.weight b.w)*(v.weight b.w-4)*mellinConstant b.w*gammaSix b:=by
 have H(j:Fin 3):Integrable (Mixed.weighted b (derivativeProfile b.w (v.edges j))) pairs:=(actual_derivative_transform b _).1
 have E(uv:Pair):Mixed.weighted b (rowProfile v b.w) uv=∑j:Fin 3,Mixed.weighted b (derivativeProfile b.w (v.edges j)) uv:=by
   unfold rowProfile Mixed.weighted;rw [Finset.mul_sum]
 constructor
 · exact (integrable_finsetSum Finset.univ (fun j _=>H j)).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_finsetSum Finset.univ (fun j _=>H j)]
   simp_rw [(actual_derivative_transform b _).2]
   rw [←Finset.mul_sum,actual_row_poly];ring
end Vertex
#print axioms actual_derivative_density
#print axioms actual_derivative_transform
#print axioms Vertex.actual_row_transform
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
