import AdS5CFT4.Gauge.BitThreadBallFlow
/-! Actual pointwise flux calibration of a hemispherical RT graph.
General graph bound is independent of the geodesic flow. The integrated
comparison uses ordinary Stokes, shared boundary and orientation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread
open Real Matrix Finset
open scoped BigOperators

abbrev X3:=Fin 3→ℝ

def normalGraph (b:X3):X4:=Fin.cases 1 (fun i=> -b i)
def tangentGraph (b:X3)(j:Fin 3):X4:=Fin.cases (b j) (fun i=>if i=j then 1 else 0)
def induced (L z:ℝ)(b:X3):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
  ∑a:Ix,∑c:Ix,metric L z a c*tangentGraph b i a*tangentGraph b j c

def areaDensity(L z:ℝ)(b:X3):ℝ:=sqrt (induced L z b).det

def fluxDensity(L z:ℝ)(V:X4)(b:X3):ℝ:=volume L z*(∑i:Ix,V i*normalGraph b i)

theorem induced_entries(L z:ℝ)(b:X3)(i j:Fin 3):
    induced L z b i j=(L^2/z^2)*((if i=j then 1 else 0)+b i*b j):=by
  simp only [induced,metric,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
  rw [Fin.sum_univ_succ]
  simp only [tangentGraph,Fin.cases_zero,Fin.cases_succ,ite_mul,zero_mul,mul_ite,one_mul,mul_one,mul_zero]
  simp
  by_cases H:i=j
  · subst j; simp; ring
  · simp [H,Ne.symm H];ring

theorem induced_det(L z:ℝ)(b:X3):
    (induced L z b).det=(L^2/z^2)^3*(1+(b 0)^2+(b 1)^2+(b 2)^2):=by
  rw [det_fin_three]
  simp only [induced_entries]
  norm_num
  ring

theorem actual_graph_area {L z:ℝ}(Lp:0<L)(zp:0<z)(b:X3):
    areaDensity L z b=L^3/z^3*sqrt (∑i:Ix,normalGraph b i^2):=by
  unfold areaDensity
  rw [induced_det,show (L^2/z^2)^3=(L^3/z^3)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  congr 1
  norm_num [normalGraph,Fin.sum_univ_succ]
  ring

theorem actual_graph_capacity {L z:ℝ}(Lp:0<L)(zp:0<z)(V:X4)(b:X3)
    (bound:normSq L z V≤1):fluxDensity L z V b≤areaDensity L z b:=by
  rw [actual_norm] at bound
  have S:(∑i:Ix,V i^2)≤(z/L)^2:=by
    have H:(∑i:Ix,V i^2)≤1/(L^2/z^2):=(le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using bound)
    convert H using 1 <;> field_simp [Lp.ne',zp.ne']
  have N:0≤∑i:Ix,normalGraph b i^2:=sum_nonneg fun i _=>sq_nonneg _
  have C:=sum_mul_sq_le_sq_mul_sq (univ:Finset Ix) V (normalGraph b)
  have C':(∑i:Ix,V i*normalGraph b i)^2≤(z/L)^2*(∑i:Ix,normalGraph b i^2):=
    C.trans (mul_le_mul_of_nonneg_right S N)
  have R:(∑i:Ix,V i*normalGraph b i)≤(z/L)*sqrt (∑i:Ix,normalGraph b i^2):=by
    have h:=sq_sqrt N
    have p:0≤z/L*sqrt (∑i:Ix,normalGraph b i^2):=by positivity
    apply le_of_not_gt
    intro H
    have HH:((z/L)*sqrt (∑i:Ix,normalGraph b i^2))^2<(∑i:Ix,V i*normalGraph b i)^2:=sq_lt_sq' (by linarith) H
    rw [mul_pow,h] at HH
    linarith
  rw [fluxDensity,actual_graph_area Lp zp,volume]
  calc
    _≤L^4/z^4*((z/L)*sqrt (∑i:Ix,normalGraph b i^2)):=mul_le_mul_of_nonneg_left R (by positivity)
    _=_:=by field_simp [Lp.ne',zp.ne']

def capSlope(X:X4):X3:=fun i=>-X i.succ/X 0
def capHeight (R:ℝ)(x:X3):ℝ:=sqrt (R^2-(x 0)^2-(x 1)^2-(x 2)^2)

theorem cap_height_jet {R:ℝ}(x:X3)(i:Fin 3)(pos:0<R^2-(x 0)^2-(x 1)^2-(x 2)^2):
    HasDerivAt (fun s=>capHeight R (Function.update x i s)) (-x i/capHeight R x) (x i):=by
  have N:HasDerivAt (fun s:ℝ=>R^2-(Function.update x i s 0)^2-(Function.update x i s 1)^2-
    (Function.update x i s 2)^2) (-2*x i) (x i):=by
    fin_cases i <;> norm_num [Function.update_apply]
    · have D:=((hasDerivAt_id' (x 0)).fun_pow 2).const_sub (R^2)
      have E:=D.congr_deriv (show _= -(2*x 0) by ring)
      exact E
    · have D:=((hasDerivAt_id' (x 1)).fun_pow 2).const_sub (R^2-(x 0)^2)
      have E:=D.congr_deriv (show _= -(2*x 1) by ring)
      exact E
    · have D:=((hasDerivAt_id' (x 2)).fun_pow 2).const_sub (R^2-(x 0)^2-(x 1)^2)
      have E:=D.congr_deriv (show _= -(2*x 2) by ring)
      exact E
  have He:Function.update x i (x i)=x:=by ext j; by_cases h:j=i <;> simp [Function.update_apply,h]
  have nz: R^2-(Function.update x i (x i) 0)^2-(Function.update x i (x i) 1)^2-
    (Function.update x i (x i) 2)^2 ≠ 0 :=by rw [He]; exact pos.ne'
  apply (N.sqrt nz).congr_deriv
  rw [He]
  unfold capHeight
  ring

theorem cap_normal {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0)
    (H:r2 X+(X 0)^2=R^2):
    ∀ i:Ix,flow L R X i=(X 0)^2/(L*R)*normalGraph (capSlope X) i:=by
  have U:u R X=0:=by unfold u;rw [H,sub_self,zero_div]
  intro i
  unfold flow
  rw [U]
  fin_cases i
  · change (X 0)^2/(L*(1+0^2)^2)*u1 R X 0=(X 0)^2/(L*R)*1
    rw [u1,if_pos rfl]
    field_simp [Lp.ne',Rp.ne',zp.ne']
    linarith [H]
  · change (X 0)^2/(L*(1+0^2)^2)*u1 R X 1=(X 0)^2/(L*R)*(-(-X 1/X 0))
    norm_num [u1]
    field_simp [Lp.ne',Rp.ne',zp.ne']
  · change (X 0)^2/(L*(1+0^2)^2)*u1 R X 2=(X 0)^2/(L*R)*(-(-X 2/X 0))
    norm_num [u1]
    field_simp [Lp.ne',Rp.ne',zp.ne']
  · change (X 0)^2/(L*(1+0^2)^2)*u1 R X 3=(X 0)^2/(L*R)*(-(-X 3/X 0))
    norm_num [u1]
    field_simp [Lp.ne',Rp.ne',zp.ne']

theorem calibrated_cap {L R:ℝ}(Lp:0<L)(Rp:0<R)(X:X4)(zp:0<X 0)
    (H:r2 X+(X 0)^2=R^2):
    fluxDensity L (X 0) (flow L R X) (capSlope X)=areaDensity L (X 0) (capSlope X):=by
  have E:∑i:Ix,normalGraph (capSlope X) i^2=(R/X 0)^2:=by
    norm_num [normalGraph,capSlope,Fin.sum_univ_succ]
    field_simp [zp.ne']; unfold r2 at H; linarith
  rw [actual_graph_area Lp zp,E,sqrt_sq (by positivity),fluxDensity,volume]
  simp_rw [cap_normal Lp Rp X zp H, mul_assoc,←sq,←Finset.mul_sum,E]
  field_simp [Lp.ne',Rp.ne',zp.ne']

#print axioms induced_det
#print axioms actual_graph_capacity
#print axioms cap_height_jet
#print axioms calibrated_cap
end AdS5CFT4.Gauge.BitThread
