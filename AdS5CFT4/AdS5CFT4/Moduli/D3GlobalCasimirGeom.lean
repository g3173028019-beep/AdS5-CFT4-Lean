import AdS5CFT4.Moduli.D3PhaseBoundary
import AdS5CFT4.Moduli.LocalizedSphere8
import AdS5CFT4.Moduli.D3BoundaryFluid
/-! Absolute local counterterm-subtracted Brown–York stress for global
Schwarzschild–AdS5 (including thermal AdS). Same outward-normal and
stress sign as the previously checked planar case. The real intrinsic
S³ cutoff Einstein tensor supplies the necessary curvature term,
which vanishes in that planar case. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.Casimir
open Real Filter Set Localized Black
open scoped BigOperators Topology
abbrev B:=Black.Bx
open Black.Bx

def induced(L m r:ℝ)(i j:B):ℝ:=
  Black.metric 1 r (Global.F L m r) (Black.injectB i) (Black.injectB j)
def outwardK(L m r:ℝ)(i j:B):ℝ:=
  -Global.roundConnection (Global.F L m) r Black.Ix.r (Black.injectB i) (Black.injectB j)/
    sqrt (Global.F L m r)
def traceK(L m r:ℝ):ℝ:=Black.sum4 (fun i=>outwardK L m r i i/induced L m r i i)

theorem induced_entries(L m r:ℝ)(i j:B):
    induced L m r i j=match i,j with
      | t,t=>-Global.F L m r
      | y i,y j=>δ i j*r^2
      | _,_=>0:=by
  cases i<;>cases j<;>simp [induced,Black.metric,Black.injectB,δ,ite_mul,mul_ite]
theorem outward_entries {L m r:ℝ}(rp:0<r)(fp:0<Global.F L m r)(i j:B):
    outwardK L m r i j=match i,j with
      | t,t=>-sqrt (Global.F L m r)*Global.FD L m r/2
      | y i,y j=>δ i j*r*sqrt (Global.F L m r)
      | _,_=>0:=by
  unfold outwardK
  rw [Global.round_components rp (Global.dF L m rp)]
  have s:sqrt (Global.F L m r)≠0:=(sqrt_pos.mpr fp).ne'
  have h:(sqrt (Global.F L m r))^2=Global.F L m r:=sq_sqrt fp.le
  cases i<;>cases j<;>simp [Black.injectB,Global.angular,Black.symbols,δ,ite_mul,mul_ite]
  all_goals rw [←h]
  all_goals simp only [sqrt_sq (sqrt_nonneg _)]
  all_goals try split_ifs
  all_goals field_simp [s] <;>ring
theorem traceK_exact {L m r:ℝ}(rp:0<r)(fp:0<Global.F L m r):
    traceK L m r=Global.FD L m r/(2*sqrt (Global.F L m r))+3*sqrt (Global.F L m r)/r:=by
  unfold traceK
  simp only [outward_entries rp fp,induced_entries,Black.sum4,δ,if_true,mul_one,one_mul]
  simp [Finset.sum_const]
  have h:sqrt (Global.F L m r)^2=Global.F L m r:=sq_sqrt fp.le
  rw [←h]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp [rp.ne',(sqrt_pos.mpr fp).ne']

/-- Genuine intrinsic metric jets of the static cutoff cylinder.
Only its internal S³ Christoffel derivatives survive; the time
coefficient and scale r are constant in boundary directions. -/
def boundaryMetric(L m r:ℝ)(z:Ang 3)(i j:B):ℝ:=match i,j with
  | y i,y j=>r^2*graphMetric z i j
  | i,j=>induced L m r i j
def boundaryAngularJet(r:ℝ)(z:Ang 3)(k i j:B):ℝ:=match k,i,j with
  | y k,y i,y j=>r^2*graphJet z k i j
  | _,_,_=>0
def boundarySecond(r:ℝ)(l k i j:B):ℝ:=match l,k,i,j with
  | y l,y k,y i,y j=>r^2*graphSecond k l i j
  | _,_,_,_=>0
theorem actual_boundary_second(r:ℝ)(l:Fin 3)(k i j:B):
    HasDerivAt (fun s=>boundaryAngularJet r (ypath (0:Ang 3) l s) k i j)
      (boundarySecond r (y l) k i j) 0:=by
  cases k<;>cases i<;>cases j<;>simp only [boundaryAngularJet,boundarySecond]
  all_goals first | exact hasDerivAt_const _ _ | exact (graphSecond_actual _ _ _ _).const_mul _
theorem boundary_first_origin(L m r:ℝ)(l:Fin 3)(i j:B):
    HasDerivAt (fun s=>boundaryMetric L m r (ypath (0:Ang 3) l s) i j) 0 0:=by
  cases i<;>cases j<;>simp only [boundaryMetric]
  all_goals first | exact hasDerivAt_const _ _ | skip
  rename_i i j
  apply ((graphMetric_jet (y:=(0:Ang 3)) (by simp [ysq]) l i j).const_mul (r^2)).congr_deriv
  rw [(graph_origin i j l).2,mul_zero]
def boundaryInverse(L m r:ℝ)(i j:B):ℝ:=match i,j with
  | t,t=> -1/Global.F L m r
  | y i,y j=>δ i j/r^2
  | _,_=>0
def boundaryGammaD(L m r:ℝ)(l k i j:B):ℝ:=
  Black.sum4 (fun p=>boundaryInverse L m r k p/2*(boundarySecond r l i p j+
     boundarySecond r l j p i-boundarySecond r l p i j))
def intrinsicGamma(l k i j:B):ℝ:=match l,k,i,j with
  | y l,y k,y i,y j=>(graphSecond i l k j+graphSecond j l k i-graphSecond k l i j)/2
  | _,_,_,_=>0
theorem boundary_Gamma_actual {L m r:ℝ}(rp:0<r)(l k i j:B):
    boundaryGammaD L m r l k i j=intrinsicGamma l k i j:=by
  unfold boundaryGammaD
  cases l<;>cases k<;>cases i<;>cases j<;>simp [Black.sum4,boundaryInverse,boundarySecond,
    intrinsicGamma,δ,ite_div,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals field_simp [rp.ne'] <;>ring
def boundaryRicci(L m r:ℝ)(i j:B):ℝ:=
  Black.sum4 (fun k=>boundaryGammaD L m r k k i j-boundaryGammaD L m r j k i k)
def boundaryRicciEntries(i j:B):ℝ:=match i,j with
  | y i,y j=>2*δ i j
  | _,_=>0
theorem boundary_ricci_actual {L m r:ℝ}(rp:0<r)(i j:B):
    boundaryRicci L m r i j=boundaryRicciEntries i j:=by
  unfold boundaryRicci
  simp only [boundary_Gamma_actual rp]
  cases i<;>cases j<;>simp [Black.sum4,intrinsicGamma,boundaryRicciEntries]
  rename_i i j
  have e:=intrinsic_round i j
  norm_num at e
  rw [←e]
  unfold intrinsicRicci
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold graphSecond
  ring

def boundaryScalar(L m r:ℝ):ℝ:=
  Black.sum4 (fun i=>Black.sum4 (fun j=>boundaryInverse L m r i j*boundaryRicci L m r i j))
theorem boundary_scalar_actual {L m r:ℝ}(rp:0<r):boundaryScalar L m r=6/r^2:=by
  unfold boundaryScalar
  simp only [boundary_ricci_actual rp]
  simp [Black.sum4,boundaryInverse,boundaryRicciEntries,δ,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  ring
def intrinsicEinstein(L m r:ℝ)(i j:B):ℝ:=
  boundaryRicci L m r i j-boundaryScalar L m r*induced L m r i j/2
theorem intrinsic_Einstein_actual {L m r:ℝ}(rp:0<r)(i j:B):
    intrinsicEinstein L m r i j=match i,j with
      | t,t=>3*Global.F L m r/r^2
      | y i,y j=> -δ i j
      | _,_=>0:=by
  unfold intrinsicEinstein
  rw [boundary_ricci_actual rp,boundary_scalar_actual rp,induced_entries]
  cases i<;>cases j<;>simp [boundaryRicciEntries]
  all_goals field_simp [rp.ne'] <;>ring

def actualStress(L m G r:ℝ)(i j:B):ℝ:=
  (r/L)^2*(-outwardK L m r i j+(traceK L m r-3/L)*induced L m r i j+
    L/2*intrinsicEinstein L m r i j)/(8*π*G)
theorem actual_stress_diagonal {L m G r:ℝ}(lp:0<L)(gp:0<G)(rp:0<r)(fp:0<Global.F L m r):
    actualStress L m G r t t=
      (r/L)^2*Global.F L m r*(3/L-3*sqrt (Global.F L m r)/r+3*L/(2*r^2))/(8*π*G)∧
    ∀i:Fin 3,actualStress L m G r (y i) (y i)=
      (r/L)^2*(r^2*Global.FD L m r/(2*sqrt (Global.F L m r))+
        2*r*sqrt (Global.F L m r)-3*r^2/L-L/2)/(8*π*G):=by
  unfold actualStress
  simp only [outward_entries rp fp,traceK_exact rp fp,induced_entries,intrinsic_Einstein_actual rp]
  simp [δ]
  constructor
  · have h:sqrt (Global.F L m r)^2=Global.F L m r:=sq_sqrt fp.le
    rw [←h]
    simp only [sqrt_sq (sqrt_nonneg _)]
    field_simp [rp.ne',lp.ne',gp.ne',(sqrt_pos.mpr fp).ne',pi_ne_zero]
    ring
  · field_simp [rp.ne',lp.ne',gp.ne',(sqrt_pos.mpr fp).ne',pi_ne_zero]
    ring

#print axioms outward_entries
#print axioms boundary_ricci_actual
#print axioms actual_stress_diagonal
end AdS5CFT4.Moduli.Global.Casimir
