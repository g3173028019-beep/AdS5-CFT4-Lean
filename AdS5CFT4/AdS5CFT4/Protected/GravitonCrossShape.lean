import AdS5CFT4.Protected.GravitonProjective
import AdS5CFT4.Protected.GravitonSimplexEdges
import AdS5CFT4.Protected.BFExchangeCrossShape
/-! # Full Einstein exchange as a physical cross-ratio profile
The three true projective variables are rescaled with their original measure.
No scalar or boundary-OPE Mellin residue is used in defining the profile. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real MeasureTheory Set Filter Contact Four Mellin Simplex
namespace Pattern
def left:Pattern→Edge | .ee | .eb=>.ae | .be | .bb=>.ab | .tr=>.be
def right:Pattern→Edge | .ee | .be=>.ce | .eb | .bb=>.bc | .tr=>.ac
lemma distinct (g:Pattern):g.left≠g.right:=by cases g <;> decide
def rawEdge (s:Six) (p:Shape):Edge→ℝ
  | .ab=>s.ab*p.1 | .ac=>s.ac*p.2.1 | .ae=>s.ae*p.2.2
  | .bc=>s.bc*p.1*p.2.1 | .be=>s.be*p.1*p.2.2 | .ce=>s.ce*p.2.1*p.2.2
private lemma convert_edge (s:Six) (p:Shape) (i:Edge):
  rawEdge s (s.sy*p.1,(s.sz*p.2.1,s.sx*p.2.2)) i=s.F*Edge.mono s.crossU s.crossV p.2.2 p.1 p.2.1 i:=by
  cases i <;> unfold rawEdge Six.sy Six.sz Six.sx Six.F Six.crossU Six.crossV Edge.mono <;>
    dsimp <;> field_simp [s.h1.ne',s.h4.ne',s.h6.ne'] <;> ring
def rawG (g:Pattern) (s:Six) (p:Shape):=rawEdge s p g.left/s.rawQ p*(rawEdge s p g.right/s.rawQ p)*(p.2.1/(s.be*s.rawQ p^3))
def base (uv:Pair) (p:Shape):=p.2.1/(uv.1*(Mellin.Q uv.1 uv.2 p.2.2 p.1 p.2.1)^3)
def cross (g:Pattern) (uv:Pair):=∫ p:Shape,(g.left.frac p uv*g.right.frac p uv)*base uv p ∂triples
lemma calibrate (g:Pattern) (s:Six):(∫ p,g.rawG s p ∂triples)=(s.ab*s.ce)⁻¹^2*g.cross (s.crossU,s.crossV):=by
  have F:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
  have U:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
  have V:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
  have K:s.sy*s.sz*s.sx*s.sz/(s.be*s.F^3)=(s.ab*s.ce)⁻¹^2/s.crossU:=by
    unfold Six.sy Six.sz Six.sx Six.F Six.crossU;field_simp [s.h1.ne',s.h4.ne',s.h5.ne',s.h6.ne'] <;> ring
  rw [cross,diagonal_integral (A:=s.sy) (B:=s.sz) (C:=s.sx) (div_pos s.h2 s.h4) (div_pos s.h1 s.h4) (div_pos s.h2 s.h6),←integral_const_mul]
  apply integral_congr_ae;filter_upwards [cone_ae] with p hp
  have y:0<p.1:=hp.1;have z:0<p.2.1:=hp.2.1;have x:0<p.2.2:=hp.2.2
  let Q:=Mellin.Q s.crossU s.crossV p.2.2 p.1 p.2.1;have q:0<Q:=by unfold Q Mellin.Q;positivity
  let A:=Edge.mono s.crossU s.crossV p.2.2 p.1 p.2.1 g.left
  let B:=Edge.mono s.crossU s.crossV p.2.2 p.1 p.2.1 g.right
  unfold rawG base Edge.frac;rw [convert_edge,convert_edge,s.qcal];dsimp only
  change (s.sy*s.sz*s.sx)*(s.F*A/(s.F*Q)*(s.F*B/(s.F*Q))*(s.sz*p.2.1/(s.be*(s.F*Q)^3)))=(s.ab*s.ce)⁻¹^2*(A/Q*(B/Q)*(p.2.1/(s.crossU*Q^3)))
  calc _=(s.sy*s.sz*s.sx*s.sz/(s.be*s.F^3))*(A*B*p.2.1/Q^5):=by field_simp [F.ne',s.h5.ne',q.ne'] <;> ring
       _=_:=by rw [K];field_simp [q.ne',U.ne'] <;> ring
theorem actual_calibrated (g:Pattern) {x y w v:E4} (h:separated x y w v):
  (∫ X,g.actual x w y v X ∂halfSpace 4)/(dist w v^2)=
   ((dist x w*dist y v)^2)⁻¹^2*(24*π^2/g.dbl*g.cross (U x y w v,V x y w v)):=by
  have H:separated x w y v:=⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  let s:=distances h
  have D (p:Shape):projectiveQ x w y v p=s.rawQ p:=by unfold projectiveQ pairsQ coords s distances Six.rawQ;dsimp;ring
  have raw (p:Shape):g.proj x w y v p/dist w v^2=g.rawG s p:=by
    unfold proj rawG;rw [D];cases g <;> simp only [tag6,coords,extra,coef,select,left,right,rawEdge,s,distances] <;>
      simp [dist_comm v x,dist_comm v y,dist_comm w x,div_eq_mul_inv,mul_inv_rev] <;> ring
  have U1:s.crossU=U x y w v:=by unfold s distances Six.crossU U;dsimp;ring
  have V1:s.crossV=V x y w v:=by unfold s distances Six.crossV V;dsimp;rw [dist_comm w y];ring
  rw [true_projective g H,mul_div_assoc,←integral_div];simp_rw [raw];rw [calibrate,U1,V1]
  change _*((dist x w^2*dist y v^2)⁻¹^2*_)=_;rw [←mul_pow];ring
end Pattern
def amplitude (U V:ℝ):= -256*π^2*five (Pattern.ee.cross (U,V)/Pattern.ee.dbl) (Pattern.eb.cross (U,V)/Pattern.eb.dbl)
  (Pattern.be.cross (U,V)/Pattern.be.dbl) (Pattern.bb.cross (U,V)/Pattern.bb.dbl) (Pattern.tr.cross (U,V)/Pattern.tr.dbl)
theorem physical_graviton {x y w v:E4} (h:separated x y w v):
    exchange x w y v=((dist x w*dist y v)^2)⁻¹^2*amplitude (U x y w v) (V x y w v):=by
  have H:separated x w y v:=⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  rw [genuine_four H];unfold combination amplitude five
  change -32/(3*dist w v^2)*five _ _ _ _ _=_
  unfold five
  have ee:=Pattern.actual_calibrated .ee h;have eb:=Pattern.actual_calibrated .eb h;have be:=Pattern.actual_calibrated .be h
  have bb:=Pattern.actual_calibrated .bb h;have tr:=Pattern.actual_calibrated .tr h
  simp only [Pattern.actual,Pattern.select] at ee eb be bb tr
  linear_combination (-32/3:ℝ)*(ee-eb-be+bb+tr)
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.physical_graviton
