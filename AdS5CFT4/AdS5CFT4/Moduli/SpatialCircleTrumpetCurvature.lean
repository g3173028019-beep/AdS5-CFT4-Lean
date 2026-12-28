import AdS5CFT4.Moduli.SpatialCircleTrumpet
/-! Genuine two-dimensional curvature of the local Buscher metric:
start with actual coordinate inverse metric and actual coordinate
differentiation, not an assumed trumpet curvature. -/
noncomputable section
set_option maxRecDepth 2000
namespace AdS5CFT4.Moduli.SpatialCircle.Trumpet
open Real Matrix Filter Set Finset Polyakov
open scoped Matrix Topology
abbrev I2:=Fin 2

def cov2(G:ℝ→ℝ)(C r:ℝ)(i j:I2):ℝ:=Matrix.diagonal ![1/G r,C^2/G r] i j
def inv2(G:ℝ→ℝ)(C r:ℝ)(i j:I2):ℝ:=Matrix.diagonal ![G r,G r/C^2] i j
def dcoord(i:I2)(f:ℝ→ℝ)(r:ℝ):ℝ:=if i=0 then deriv f r else 0
def conn2(G:ℝ→ℝ)(C r:ℝ)(k i j:I2):ℝ:=
  ∑l:I2,inv2 G C r k l/2*(dcoord i (fun r=>cov2 G C r l j) r+
    dcoord j (fun r=>cov2 G C r l i) r-dcoord l (fun r=>cov2 G C r i j) r)

def coeff(C:ℝ)(k i j:I2):ℝ:=if k=0 then (if i=j then (if i=0 then -1 else C^2) else 0) else if i=j then 0 else -1
def connFactor(G D:ℝ→ℝ)(r:ℝ):ℝ:=D r/(2*G r)
def derivativeFactor(G D:ℝ→ℝ)(dd r:ℝ):ℝ:=dd/(2*G r)-(D r)^2/(2*(G r)^2)

theorem inverse_original(G:ℝ→ℝ)(C r:ℝ)(ge:G r≠0)(ce:C≠0):
    (Matrix.of (inv2 G C r))*Matrix.of (cov2 G C r)=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [cov2,inv2,Matrix.diagonal_apply,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.one_apply] <;>field_simp [ge,ce]

theorem actual_metric_d {G:ℝ→ℝ}{r d C:ℝ}(hg:HasDerivAt G d r)(gp:0<G r)(i j k:I2):
    dcoord k (fun t=>cov2 G C t i j) r=
      if k=0∧i=j then (if i=0 then -d/(G r)^2 else -C^2*d/(G r)^2) else 0:=by
  have J0:deriv (fun t=>1/G t) r= -d/(G r)^2:=by
    rw [show (fun t=>1/G t)=G⁻¹ by funext t;simp [one_div]]
    exact (hg.inv gp.ne').deriv
  have J1:deriv (fun t=>C^2/G t) r= -C^2*d/(G r)^2:=by
    convert ((hg.inv gp.ne').const_mul (C^2)).deriv using 1 <;>simp [div_eq_mul_inv] <;>ring
  fin_cases i <;>fin_cases j <;>fin_cases k <;>
    norm_num [dcoord,cov2,Matrix.diagonal_apply,Fin.ext_iff]
  all_goals first | exact J0 | exact J1 | simpa [one_div,div_eq_mul_inv] using J0 | simpa [div_eq_mul_inv] using J1

theorem actual_conn {G D:ℝ→ℝ}{r C:ℝ}(hg:HasDerivAt G (D r) r)(gp:0<G r)(cp:0<C)(k i j:I2):
    conn2 G C r k i j=coeff C k i j*connFactor G D r:=by
  have E:conn2 G C r k i j=
      ![G r,G r/C^2] k/2*(dcoord i (fun t=>cov2 G C t k j) r+
      dcoord j (fun t=>cov2 G C t k i) r-dcoord k (fun t=>cov2 G C t i j) r):=by
    unfold conn2 inv2
    simp [Matrix.diagonal_apply,ite_div,ite_mul]
  rw [E,actual_metric_d hg gp,actual_metric_d hg gp,actual_metric_d hg gp]
  fin_cases k <;>fin_cases i <;>fin_cases j <;>
    norm_num [coeff,connFactor] <;>field_simp [gp.ne',cp.ne'] <;>ring

theorem actual_conn_factor_jet {G D:ℝ→ℝ}{r dd:ℝ}(hg:HasDerivAt G (D r) r)
    (hd:HasDerivAt D dd r)(gp:0<G r):
    HasDerivAt (connFactor G D) (derivativeFactor G D dd r) r:=by
  have J:=hd.div (hg.const_mul 2) (show 2*G r≠0 by positivity)
  apply J.congr_deriv
  unfold derivativeFactor
  field_simp [gp.ne'] <;>ring

theorem actual_connection_jet {G D:ℝ→ℝ}{r C dd:ℝ}(cp:0<C)
    (near:∀ᶠ t in 𝓝 r,0<G t∧HasDerivAt G (D t) t)(hd:HasDerivAt D dd r)
    (k i j l:I2):
    dcoord l (fun t=>conn2 G C t k i j) r=
      if l=0 then coeff C k i j*derivativeFactor G D dd r else 0:=by
  unfold dcoord
  split_ifs with h
  · have H:=near.self_of_nhds
    have J:HasDerivAt (fun t=>coeff C k i j*connFactor G D t)
      (coeff C k i j*derivativeFactor G D dd r) r:=
      (actual_conn_factor_jet H.2 hd H.1).const_mul _
    have E:(fun t=>conn2 G C t k i j)=ᶠ[𝓝 r](fun t=>coeff C k i j*connFactor G D t):=by
      filter_upwards [near] with t ht
      exact actual_conn ht.2 ht.1 cp k i j
    rw [E.deriv_eq,J.deriv]
  · rfl

def ricci2(G:ℝ→ℝ)(C r:ℝ)(i j:I2):ℝ:=
  (∑k:I2,(dcoord k (fun t=>conn2 G C t k i j) r-dcoord j (fun t=>conn2 G C t k i k) r))+
  (∑l:I2,(∑k:I2,conn2 G C r k l k)*conn2 G C r l i j)-
  (∑k:I2,∑l:I2,conn2 G C r k j l*conn2 G C r l i k)
def scalar2(G:ℝ→ℝ)(C r:ℝ):ℝ:=∑i:I2,∑j:I2,inv2 G C r i j*ricci2 G C r i j

theorem actual_Ricci2 {G D:ℝ→ℝ}{r C dd:ℝ}(cp:0<C)
    (near:∀ᶠ t in 𝓝 r,0<G t∧HasDerivAt G (D t) t)(hd:HasDerivAt D dd r)(i j:I2):
    ricci2 G C r i j=Matrix.diagonal ![derivativeFactor G D dd r,C^2*derivativeFactor G D dd r] i j:=by
  have H:=near.self_of_nhds
  unfold ricci2
  simp only [Fin.sum_univ_two]
  simp only [actual_connection_jet cp near hd,actual_conn H.2 H.1 cp]
  fin_cases i <;>fin_cases j <;>norm_num [coeff,Matrix.diagonal_apply] <;>ring

theorem actual_scalar2 {G D:ℝ→ℝ}{r C dd:ℝ}(cp:0<C)
    (near:∀ᶠ t in 𝓝 r,0<G t∧HasDerivAt G (D t) t)(hd:HasDerivAt D dd r):
    scalar2 G C r=dd-(D r)^2/G r:=by
  have gp:=near.self_of_nhds.1
  unfold scalar2
  simp_rw [actual_Ricci2 cp near hd]
  norm_num [Fin.sum_univ_two,inv2,Matrix.diagonal_apply,derivativeFactor]
  field_simp [gp.ne',cp.ne'] <;>ring

def curvature(L H α r:ℝ):ℝ:=scalar2 (F L H) (circumferenceFactor L H α) r
theorem actual_dual_cov {L H α r:ℝ}(lp:0<L)(hp:0<H)(i j:I2):
    cov2 (F L H) (circumferenceFactor L H α) r i j=(dualFromBuscher L H α r) i j:=by
  rw [local_Buscher_metric lp hp]
  rfl
theorem real_trumpet_curvature {L H α r:ℝ}(lp:0<L)(hp:0<H)(ap:0<α)(hr:H<r):
    curvature L H α r=FDD L H r-(FD L H r)^2/F L H r:=by
  have near:∀ᶠ t in 𝓝 r,0<F L H t∧HasDerivAt (F L H) (FD L H t) t:=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact ⟨lapse_pos lp hp ht,Black.lapse_derivative L H (hp.trans ht)⟩
  unfold curvature
  exact actual_scalar2 (mul_pos ap (κ_pos lp hp)) near (Black.lapse_second L H (hp.trans hr))

#print axioms actual_conn
#print axioms actual_Ricci2
#print axioms actual_scalar2
#print axioms actual_dual_cov
#print axioms real_trumpet_curvature
end AdS5CFT4.Moduli.SpatialCircle.Trumpet
