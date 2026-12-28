import AdS5CFT4.Localization.DefectBPSSinhExact
import AdS5CFT4.Localization.DefectTopOPE
import AdS5CFT4.Localization.ChiralBesselRecurrence
import AdS5CFT4.Localization.DefectBPSDerivative
/-! Actual measured planar protected OPE F(g) (arXiv:2203.09556
Eq.2.29–30) from the real topological measure at finite coupling.
The true Gaussian-circle planar response fixes B(g). The equality
of these localized observables with the topological protected
three-point coefficient and near-BPS Bremsstrahlung is the physical
Ward/localization input, not a proof of the curvature function. -/
noncomputable section
open Real Filter
namespace AdS5CFT4.Localization.DefectBPS
open DefectTopOPE DefectTopMoment DefectTopSaddle WilsonZeros

lemma bs_pos(n:ℕ){v:ℝ}(V:0≤v):0<shiftBessel n v:=by
  unfold shiftBessel
  have H: (shiftTerm n 0 v) ≤ ∑'k,shiftTerm n k v:=
    (shift_summable n v).le_tsum 0 (fun k _=>by unfold shiftTerm;positivity)
  have P:0<shiftTerm n 0 v:=by simp [shiftTerm];positivity
  exact P.trans_le H

lemma J0{L:ℝ}(A:0≤L):J L 0=π*L/2*shiftBessel 1 (u L):=by
  have H:=J_exact A 0
  norm_num [mscale] at H ⊢
  convert H using 1 <;>ring

lemma J2{L:ℝ}(A:0≤L):J L 2=π*L/4*shiftBessel 2 (u L):=by
  have H:=J_exact A 1
  norm_num [mscale] at H ⊢
  convert H using 1 <;>ring

lemma J4{L:ℝ}(A:0≤L):J L 4=3*π*L/8*shiftBessel 3 (u L):=by
  have H:=J_exact A 2
  norm_num [mscale] at H ⊢
  convert H using 1 <;>ring

theorem measured_m2{L:ℝ}(A:0<L):m₂ L=L/2*shiftBessel 2 (u L)/shiftBessel 1 (u L):=by
  rw [m₂,polyEval_Xpow,sq_sqrt A.le,J0 A.le,J2 A.le]
  field_simp [A.ne',pi_ne_zero,(bs_pos 1 (v:=u L) (by unfold u;positivity)).ne']
  <;>ring

theorem measured_m4{L:ℝ}(A:0<L):m₄ L=3*L^2/4*shiftBessel 3 (u L)/shiftBessel 1 (u L):=by
  rw [m₄,polyEval_Xpow,show (sqrt L)^4=((sqrt L)^2)^2 by ring,sq_sqrt A.le,J0 A.le,J4 A.le]
  field_simp [A.ne',pi_ne_zero,(bs_pos 1 (v:=u L) (by unfold u;positivity)).ne']
  <;>ring

theorem measured_F{L:ℝ}(A:0<L):
    1+(C112 L)^2=3*shiftBessel 1 (u L)*shiftBessel 3 (u L)/(shiftBessel 2 (u L))^2:=by
  unfold C112
  rw [div_pow,sq_sqrt (Vpos A).le,V,measured_m2 A,measured_m4 A]
  have U:0≤u L:=by unfold u;positivity
  field_simp [A.ne',(bs_pos 1 U).ne',(bs_pos 2 U).ne']
  <;>ring

def Lg(g:ℝ):ℝ:=4*π*g
def Bexact(g:ℝ):ℝ:=circleResponse (fun l=>besselRatio (l/4)) ((Lg g)^2)
def Fexact(g:ℝ):ℝ:=1+(C112 (Lg g))^2

theorem Bactual{g:ℝ}(G:0<g):
    Bexact g=2*g^2*shiftBessel 2 (u (Lg g))/shiftBessel 1 (u (Lg g)):=by
  have L:0<Lg g:=by unfold Lg;positivity
  rw [Bexact,measured_planar_response (sq_pos_of_pos L)]
  change (Lg g)^2/(8*π^2)*shiftBessel 2 (u (Lg g))/shiftBessel 1 (u (Lg g))=_
  have H:(Lg g)^2/(8*π^2)=2*g^2:=by
    unfold Lg;field_simp [pi_ne_zero];ring
  rw [H]

lemma bs_rec{v:ℝ}(V:0≤v):
    shiftBessel 1 v-2*shiftBessel 2 v=v*shiftBessel 3 v:=by
  have H:=ChiralBesselRecurrence.recurrence 1 V
  change shiftBessel 1 v-((1:ℝ)+1)*shiftBessel (1+1) v=v*shiftBessel (1+2) v at H
  norm_num at H
  exact H

theorem physical_F{g:ℝ}(G:0<g):
    Fexact g=3*(g^2-Bexact g)/(π^2*(Bexact g)^2):=by
  have L:0<Lg g:=by unfold Lg;positivity
  have U:0≤u (Lg g):=by unfold u;positivity
  have H:=bs_rec U
  rw [Fexact,measured_F L,Bactual G]
  generalize A:shiftBessel 1 (u (Lg g))=a at H ⊢
  generalize B:shiftBessel 2 (u (Lg g))=b at H ⊢
  generalize C:shiftBessel 3 (u (Lg g))=c at H ⊢
  have P:0<a:=A ▸ bs_pos 1 U
  have Q:0<b:=B ▸ bs_pos 2 U
  have E:u (Lg g)=4*π^2*g^2:=by unfold u Lg;ring
  rw [E] at H
  have H':a-2*b=4*π^2*g^2*c:=H
  calc
    _=3*a*(4*π^2*g^2*c)/(4*π^2*g^2*b^2):=by
      field_simp [Q.ne',pi_ne_zero,G.ne'] <;>ring
    _=3*a*(a-2*b)/(4*π^2*g^2*b^2):=by rw [←H']
    _=_:=by field_simp [P.ne',Q.ne',pi_ne_zero,G.ne'] <;>ring

#print axioms measured_F
#print axioms Bactual
#print axioms physical_F
end AdS5CFT4.Localization.DefectBPS
