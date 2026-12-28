import AdS5CFT4.Gauge.STUCyclotronWork
import AdS5CFT4.Gauge.STUIncoherentDrude
/-! Tie the leading weak-B multi-current cyclotron EFT to the
independently measured arbitrary unequal STU thermodynamics
and regular current absorption. This is not a generic fictitious
conductivity matrix, nor a derivation of full finite-B bulk QNM.
The zero-field regular response-to-constitutive identification,
weak-gradient regime, and physical Ward prescription remain
explicit physical inputs. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCyclotron
open Real Complex Finset Filter
open AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
def sigma(Q:Charge)(G h:ℝ):Conductivity:=STUIncoherent.regular Q G h
def density(Q:Charge)(G h:ℝ):RVec:=boundaryDensity Q 1 G h
def w(Q:Charge)(G h:ℝ):ℝ:=4*common 1 G*stateEnergy Q 1 h/3

theorem physical_w_positive {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i):0<w Q G h:=by
  unfold w common stateEnergy;positivity [horizonM_pos hp qp]

theorem actual_real_work(Q:Charge)(G h:ℝ)(x:RVec):
    realWork (sigma Q G h) x=STUIncoherent.absorption Q G h x:=
  STUIncoherent.absorption_is_matrix Q G h x

theorem damping_is_work(S:Conductivity)(B:RVec):damping S B=realWork S B:=by
  unfold damping hall realApply realWork
  norm_num [Fin.sum_univ_three]
  ring

theorem physical_magnetic_damping {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(B:RVec)(Bn:B≠0):0<damping (sigma Q G h) B:=by
  rw [damping_is_work,actual_real_work]
  exact STUIncoherent.absorption_positive gp hp qp T B Bn

theorem physical_positive_work {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(x:RVec):0≤realWork (sigma Q G h) x:=by
  by_cases Z:x=0
  · subst x;unfold realWork;norm_num
  · rw [actual_real_work];exact (STUIncoherent.absorption_positive gp hp qp T x Z).le

theorem physical_cyclotron_and_passivity {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(B:RVec)(Bn:B≠0):
    let S:=sigma Q G h
    let n:=density Q G h
    let W:=w Q G h
    let s0:=pole S n B W
    s0.re= -damping S B/W∧s0.im= -cyclotron n B/W∧s0.re<0∧
      (∃i:Fin 3,packed S n B i^2/(W:ℂ)≠0∧
        Tendsto (fun s:ℂ=>(s-s0)*response S n B W s i i) (𝓝[≠] s0)
          (𝓝 (packed S n B i^2/(W:ℂ))))∧
      (∀E:ZVec,∀s:ℂ,0≤s.re→0≤work E (constitutive S n B E (velocity S n B E W s))):=by
  intro S n W s0
  have P:0<W:=physical_w_positive gp hp qp
  have D:0<damping S B:=physical_magnetic_damping gp hp qp T B Bn
  have sym(i j:Fin 3):S i j=S j i:=STUIncoherent.symmetric Q G h i j
  obtain ⟨_,R,I,N⟩:=actual_cyclotron_pole S n B W P D
  exact ⟨R,I,N,physical_nonremovable S n B W P D,fun E s sr=>
    response_passive S n B E W s sym P D sr (physical_positive_work gp hp qp T)⟩

theorem zero_B_matches_drude {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (s:ℂ)(sn:s≠0)(i j:Fin 3):
    response (sigma Q G h) (density Q G h) (fun _=>0) (w Q G h) s i j=
      (sigma Q G h i j:ℂ)+(STUIncoherent.drude Q G i j:ℂ)/s:=by
  have W:=physical_w_positive gp hp qp
  unfold response packed hall realApply denominator damping cyclotron
  norm_num
  have E:=STUIncoherent.drude_weight_match gp hp qp i j
  have C:(STUIncoherent.drude Q G i j:ℂ)=
      (density Q G h i:ℂ)*(density Q G h j:ℂ)/(w Q G h:ℂ):=by
    unfold density w
    exact_mod_cast E
  rw [C]
  field_simp [Complex.ofReal_ne_zero.mpr W.ne',sn] <;>ring

#print axioms physical_magnetic_damping
#print axioms physical_cyclotron_and_passivity
#print axioms zero_B_matches_drude
end AdS5CFT4.Gauge.STUCyclotron
