import AdS5CFT4.Protected.MixedTensorExchangeEquation
import AdS5CFT4.Protected.MixedProcaFourContact
/-! True second scalar vertex for massive spin-two exchange with
all five frame components and its required trace term. The exchange
integrand is a sum of five explicitly weighted ordinary D diagrams.
No TT replacement of the off-shell source. The common positive
base and double-mark absolute convergence were not assumed: they
are controlled by the preceding mixed vector contact proof. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.MixedTensor
open Real VectorExchange MeasureTheory Filter Contact Four
open VectorExchange.Mixed
open scoped Topology
def G₂(a:P)(x:P)(i:I):ℝ:=fgrad (fun w=>VectorExchange.K w a^2) x i
def Gₚ(n:ℕ)(a:P)(x:P)(i:I):ℝ:=fgrad (fun w=>VectorExchange.K w a^(n+2)) x i
def overlap(n:ℕ)(a b x:P):ℝ:=(VectorExchange.K x a)^2*(VectorExchange.K x b)^(n+2)
def pairAction(n:ℕ)(a b x:P):ℝ:=inner5 (G₂ a x) (Gₚ n b x)+((-4:ℝ)+pval n*(pval n-4)-mass n)/2*overlap n a b x
def matter(n:ℕ)(a b x:P)(i j:I):ℝ:=G₂ a x i*Gₚ n b x j+Gₚ n b x i*G₂ a x j-del i j*pairAction n a b x
def tensorContraction(n:ℕ)(a b c e x:P):ℝ:=∑ i:I,∑ j:I,metric n a b x i j*matter n c e x i j
def markPair(a b x:P):ℝ:=Q a b*VectorExchange.K x a*VectorExchange.K x b
lemma dot_G₂(d:P){x a:P}(hz:0<x 0)(ha:a 0=0):inner5 d (G₂ a x)=2*(VectorExchange.K x a)^2*inner5 d (v x a):=by
 unfold G₂ inner5;simp_rw [scalarGrad hz ha,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
lemma dot_Gₚ(n:ℕ)(d:P){x a:P}(hz:0<x 0)(ha:a 0=0):inner5 d (Gₚ n a x)=pval n*(VectorExchange.K x a)^(n+2)*inner5 d (v x a):=by
 unfold Gₚ inner5;simp_rw [kg_grad n hz ha,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
lemma D_dot{x a b c:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hc:c 0=0):
 inner5 (D a b x) (v x c)=2*(markPair b c x-markPair a c x):=by
 change (∑ i:I,(v x a i-v x b i)*v x c i)=_
 simp only [sub_mul,Finset.sum_sub_distrib]
 change inner5 (v x a) (v x c)-inner5 (v x b) (v x c)=_
 rw [gradient_dot hz ha hc,gradient_dot hz hb hc]
 unfold markPair;ring
lemma pair_action(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0):pairAction n a b x= -4*pval n*overlap n a b x*markPair a b x:=by
 rw [pairAction,dot_Gₚ n _ hz hb,dot_comm (G₂ a x) (v x b),dot_G₂ _ hz ha,dot_comm (v x b) (v x a),gradient_dot hz ha hb]
 unfold overlap markPair mass;ring
private lemma traceDot(d:P):(∑ i:I,∑ j:I,del j i*d j*d i)=inner5 d d:=by simp_rw [←Finset.sum_mul,delta_contract];rfl
lemma full_contract(n:ℕ)(a b c e x:P):tensorContraction n a b c e x=hscale n a b x*(
 2*inner5 (D a b x) (G₂ c x)*inner5 (D a b x) (Gₚ n e x)-pairAction n c e x*inner5 (D a b x) (D a b x)):=by
 let d:=D a b x
 have E(i j:I):metric n a b x i j*matter n c e x i j=hscale n a b x*(
 (d i*G₂ c x i)*(d j*Gₚ n e x j)+(d i*Gₚ n e x i)*(d j*G₂ c x j)-pairAction n c e x*(del j i*d j*d i)):=by
   unfold metric matter d;rw [del_symm j i];ring
 unfold tensorContraction
 simp_rw [E,←Finset.mul_sum];simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 rw [traceDot];simp only [←Finset.sum_mul,inner5,d];ring
/-- Tensor exchange current contraction with the original trace term.
At p=2 the coefficient and five pair-marks recover the Einstein case. -/
theorem actual_full_contraction(n:ℕ){x a b c e:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hc:c 0=0)(he:e 0=0):
 tensorContraction n a b c e x= -32*(pval n)^2/((pval n+1)*(pval n+2)*Q a b)*
 (weight n a b x*overlap n c e x)*
 ((markPair b c x-markPair a c x)*(markPair b e x-markPair a e x)+markPair a b x*markPair c e x):=by
 rw [full_contract,dot_G₂ _ hz hc,dot_Gₚ n _ hz he,D_dot hz ha hb hc,D_dot hz ha hb he,pair_action n hz hc he,DD hz ha hb]
 unfold hscale overlap markPair C S
 ring
def doubleMark(n:ℕ)(a b c e i j k l:E4)(X:Point 4):ℝ:=
 Derivative.eta i j X*Derivative.eta k l X*base n a b c e X
def tensorDensity(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*
 tensorContraction n (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)
def factor(n:ℕ)(a b:E4):ℝ:= -32*(pval n)^2/((pval n+1)*(pval n+2)*dist a b^2)
def tensorDiagram(n:ℕ)(a b c e:E4):ℝ:=∫ X,tensorDensity n a b c e X ∂halfSpace 4
lemma actual_density(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 tensorDensity n a b c e X=factor n a b*(doubleMark n a b c e b c b e X-doubleMark n a b c e b c a e X-
 doubleMark n a b c e a c b e X+doubleMark n a b c e a c a e X+doubleMark n a b c e a b c e X):=by
 unfold tensorDensity
 rw [actual_full_contraction n hz (coord0 0 a) (coord0 0 b) (coord0 0 c) (coord0 0 e)]
 simp only [factor,weight,overlap,markPair,doubleMark,base,Derivative.eta,qcoord,scalar_leg,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add]
 simp only [Kraw,rpow_one,den,add_comm (X.1^2)]
 ring
lemma double_L1(n:ℕ){a b c e:E4}(h:separated a b c e)(i j k l:E4):
 Integrable (doubleMark n a b c e i j k l) (halfSpace 4):=by
 apply (base_L1 n h).mono' (by unfold doubleMark Derivative.eta base Kraw den;fun_prop)
 filter_upwards [Derivative.positive_height] with X hz
 have A:0≤Derivative.eta i j X:=by unfold Derivative.eta den;positivity
 have B:0≤Derivative.eta k l X:=by unfold Derivative.eta den;positivity
 have E:=mul_le_mul (Derivative.eta_le i j hz) (Derivative.eta_le k l hz) B (by norm_num:0≤(1:ℝ))
 rw [doubleMark,Real.norm_of_nonneg (mul_nonneg (mul_nonneg A B) (base_pos n a b c e hz).le)]
 exact (mul_le_mul_of_nonneg_right E (base_pos n a b c e hz).le).trans_eq (by ring)
theorem integrated_tensor(n:ℕ){a b c e:E4}(h:separated a b c e):
 Integrable (tensorDensity n a b c e) (halfSpace 4) ∧
 tensorDiagram n a b c e=factor n a b*((∫ X,doubleMark n a b c e b c b e X ∂halfSpace 4)-
  (∫ X,doubleMark n a b c e b c a e X ∂halfSpace 4)-
  (∫ X,doubleMark n a b c e a c b e X ∂halfSpace 4)+
  (∫ X,doubleMark n a b c e a c a e X ∂halfSpace 4)+
  (∫ X,doubleMark n a b c e a b c e X ∂halfSpace 4)):=by
 have A:=double_L1 n h b c b e
 have B:=double_L1 n h b c a e
 have C:=double_L1 n h a c b e
 have Dd:=double_L1 n h a c a e
 have E:=double_L1 n h a b c e
 have L:=((((A.sub B).sub C).add Dd).add E).const_mul (factor n a b)
 have F:tensorDensity n a b c e=ᵐ[halfSpace 4] fun X=>factor n a b*(doubleMark n a b c e b c b e X-doubleMark n a b c e b c a e X-
 doubleMark n a b c e a c b e X+doubleMark n a b c e a c a e X+doubleMark n a b c e a b c e X):=Derivative.positive_height.mono (fun _ hz=>actual_density n a b c e hz)
 constructor
 · exact L.congr F.symm
 · rw [tensorDiagram,integral_congr_ae F,integral_const_mul]
   have E1:=integral_add (((A.sub B).sub C).add Dd) E
   have E2:=integral_add ((A.sub B).sub C) Dd
   have E3:=integral_sub (A.sub B) C
   have E4':=integral_sub A B
   simp only [Pi.add_apply,Pi.sub_apply] at E1 E2 E3 E4'
   rw [E1,E2,E3,E4']
/-- Each double mark has exactly the displayed ordinary shifted
D weights. The two distances retain the literal marked pair labels. -/
theorem ordinary_double(n:ℕ)(a b c e:E4)(X:Point 4):
 doubleMark n a b c e b c b e X=dist b c^2*dist b e^2*weightedDensity 1 (n+3) 3 (n+3) a b c e X ∧
 doubleMark n a b c e b c a e X=dist b c^2*dist a e^2*weightedDensity 2 (n+2) 3 (n+3) a b c e X ∧
 doubleMark n a b c e a c b e X=dist a c^2*dist b e^2*weightedDensity 2 (n+2) 3 (n+3) a b c e X ∧
 doubleMark n a b c e a c a e X=dist a c^2*dist a e^2*weightedDensity 3 (n+1) 3 (n+3) a b c e X ∧
 doubleMark n a b c e a b c e X=dist a b^2*dist c e^2*weightedDensity 2 (n+2) 3 (n+3) a b c e X:=by
 unfold doubleMark weightedDensity base Derivative.eta den Kraw
 simp only [rpow_one,add_comm (X.1^2),pow_succ _ (n+2),pow_succ _ (n+1)]
 exact ⟨by ring,by ring,by ring,by ring,by ring⟩
end AdS5CFT4.Protected.Witten.Graviton.MixedTensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.actual_full_contraction
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.integrated_tensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.ordinary_double
