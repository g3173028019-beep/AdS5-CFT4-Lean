import AdS5CFT4.Localization.DefectBPSPhysical
import AdS5CFT4.Localization.DefectBootstrapCurvatureBounds
/-! The weak-coupling limits of the two genuinely measured protected
inputs, and the consequent leading scaled Ward RHS. The curvature
coefficient C(g)/g⁴→4 is the independent published input of Eq.2.13
in arXiv:2203.09556; no QSC perturbative contour calculation claimed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBPS
open WilsonZeros DefectBootstrap

abbrev W0:=𝓝[>] (0:ℝ)
lemma shift_at_zero(n:ℕ):shiftBessel n 0=1/(n.factorial:ℝ):=by
  rw [shift_decomp]
  have E(k:ℕ):shiftTerm n (k+1) 0=0:=by unfold shiftTerm;simp
  simp only [E,tsum_zero,add_zero]

lemma shift_weak(n:ℕ):Tendsto (fun g:ℝ=>shiftBessel n (u (Lg g))) W0 (𝓝 (1/(n.factorial:ℝ))):=by
  have C:ContinuousAt (fun g:ℝ=>u (Lg g)) 0:=by unfold u Lg;fun_prop
  have E:u (Lg 0)=0:=by unfold u Lg;ring
  have H:Tendsto (fun g:ℝ=>u (Lg g)) W0 (𝓝 0):=by
    rw [←E]
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  rw [←shift_at_zero]
  exact (shift_hasDeriv n 0).continuousAt.tendsto.comp H

theorem B_weak:Tendsto (fun g:ℝ=>Bexact g/g^2) W0 (𝓝 1):=by
  have T:=((shift_weak 2).const_mul 2).div (shift_weak 1) (by norm_num)
  norm_num at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  have P:0<g:=G
  rw [Bactual P]
  change 2*shiftBessel 2 (u (Lg g))/shiftBessel 1 (u (Lg g))=
      (2*g^2*shiftBessel 2 (u (Lg g))/shiftBessel 1 (u (Lg g)))/g^2
  field_simp [P.ne', (shift_positive 1 (v:=u (Lg g)) (by unfold u;positivity)).ne']
  <;>ring

theorem F_weak:Tendsto Fexact W0 (𝓝 2):=by
  have T:=(((shift_weak 1).const_mul 3).mul (shift_weak 3)).div ((shift_weak 2).pow 2) (by norm_num)
  norm_num at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  have P:0<g:=G
  exact (measured_F (by unfold Lg;positivity :0<Lg g)).symm

def b(g:ℝ):ℝ:=Bexact g/g^2
def c(C:ℝ→ℝ)(g:ℝ):ℝ:=C g/g^4

lemma Bscaled{g:ℝ}(G:0<g):Bexact g=g^2*b g:=by
  unfold b
  field_simp [G.ne'] <;>ring
lemma Cscaled(C:ℝ→ℝ){g:ℝ}(G:0<g):C g=g^4*c C g:=by
  unfold c
  field_simp [G.ne'] <;>ring

lemma Bpositive{g:ℝ}(G:0<g):0<Bexact g:=by
  rw [Bactual G]
  have U:0≤u (Lg g):=by unfold u;positivity
  exact div_pos (mul_pos (by positivity) (shift_positive 2 U)) (shift_positive 1 U)

lemma bpos{g:ℝ}(G:0<g):0<b g:=div_pos (Bpositive G) (pow_pos G _)

lemma rhs1_rescale(C:ℝ→ℝ){g:ℝ}(G:0<g):
    g^2*rhs1 (Bexact g) (C g) (Fexact g)=
      (b g-3*g^2*c C g)/(8*(b g)^2)+
      g^2*((7*log 2-41/8)*(Fexact g-1)+log 2):=by
  unfold rhs1
  rw [Bscaled G,Cscaled C G]
  field_simp [G.ne',(bpos G).ne']
  <;>ring

lemma rhs2_rescale(C:ℝ→ℝ){g:ℝ}(G:0<g):
    rhs2 (Bexact g) (C g) (Fexact g)=
      (1-Fexact g)/6+(2-Fexact g)*log 2+1-(c C g)/(4*(b g)^2):=by
  unfold rhs2
  rw [Bscaled G,Cscaled C G]
  field_simp [G.ne',(bpos G).ne']
  <;>ring

theorem RHS1_weak(C:ℝ→ℝ)(A:Tendsto (c C) W0 (𝓝 4)):
    Tendsto (fun g=>g^2*rhs1 (Bexact g) (C g) (Fexact g)) W0 (𝓝 (1/8:ℝ)):=by
  have B:Tendsto b W0 (𝓝 1):=B_weak
  have F:=F_weak
  have z:Tendsto (fun g:ℝ=>g^2) W0 (𝓝 0):=by
    simpa using ((continuous_id.continuousAt (x:=(0:ℝ))).tendsto.pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have M:=((B.sub (((z.mul A).const_mul 3)) ).div ((B.pow 2).const_mul 8) (by norm_num)).add
    (z.mul (((F.sub_const 1).const_mul (7*log 2-41/8)).add_const (log 2)))
  norm_num at M
  apply M.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  rw [rhs1_rescale C G]
  ring

theorem RHS2_weak(C:ℝ→ℝ)(A:Tendsto (c C) W0 (𝓝 4)):
    Tendsto (fun g=>rhs2 (Bexact g) (C g) (Fexact g)) W0 (𝓝 (-(1/6):ℝ)):=by
  have B:Tendsto b W0 (𝓝 1):=B_weak
  have F:=F_weak
  have M:=((((F.const_sub 1).div_const 6).add ((F.const_sub 2).mul_const (log 2))).add_const 1).sub
    (A.div ((B.pow 2).const_mul 4) (by norm_num))
  norm_num at M
  apply M.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  rw [rhs2_rescale C G]
  <;>ring

#print axioms B_weak
#print axioms F_weak
#print axioms RHS1_weak
#print axioms RHS2_weak
end AdS5CFT4.Localization.DefectBPS
