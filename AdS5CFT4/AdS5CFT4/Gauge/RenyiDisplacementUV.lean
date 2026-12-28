import AdS5CFT4.Gauge.RenyiDisplacementSecond
/-! Read the true normalizable coefficient from the original
radial coordinate w=1/r², rather than the horizon-fixed t=s w.
Use actual ordinary derivatives of K=(1−t)^N W at t=0; this
is the selected Taylor family through second replica order. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real Filter Set AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
def K(s N w:ℝ):ℝ:=(1-s*w)^N*W (s-1) (s*w)
def KUVD(s N w:ℝ):ℝ:=s*kJet N (s*w) (W (s-1) (s*w)) (WD (s-1) (s*w))
def normalCoefficient(s N δ:ℝ):ℝ:=s^2*(9*δ^2/64-N*(-δ/4+15*δ^2/16)+N*(N-1)/2)
def sourceCoefficient(s N δ:ℝ):ℝ:=s*(-δ/4+15*δ^2/16-N)
lemma actual_UV_trace(s N:ℝ):K s N 0=1:=by simp [K,W]
lemma actual_UV_jet {s N w:ℝ}(hw:s*w<1):HasDerivAt (K s N) (KUVD s N w) w:=by
  have H:=(true_factor_jet (N:=N) hw (W_jet (s-1) (s*w))).comp w ((hasDerivAt_id w).const_mul s)
  apply H.congr_deriv
  unfold KUVD
  ring
lemma actual_UV_second {s N w:ℝ}(hw:s*w<1):
    HasDerivAt (KUVD s N)
      (s^2*kJet2 N (s*w) (W (s-1) (s*w)) (WD (s-1) (s*w)) (WDD (s-1))) w:=by
  have H:=((true_factor_second (N:=N) hw (W_jet (s-1) (s*w)) (WD_jet (s-1) (s*w))).comp w
      ((hasDerivAt_id w).const_mul s)).const_mul s
  apply H.congr_deriv
  ring
theorem actual_source_coefficient(s N:ℝ):HasDerivAt (K s N) (sourceCoefficient s N (s-1)) 0:=by
  apply (actual_UV_jet (s:=s) (N:=N) (w:=0) (by norm_num)).congr_deriv
  unfold KUVD kJet W WD sourceCoefficient
  norm_num
  left;ring
theorem actual_normalizable_coefficient(s N:ℝ):
    HasDerivAt (deriv (K s N)) (2*normalCoefficient s N (s-1)) 0:=by
  have H:=actual_UV_second (s:=s) (N:=N) (w:=0) (by norm_num)
  have E:HasDerivAt (KUVD s N) (2*normalCoefficient s N (s-1)) 0:=by
    apply H.congr_deriv
    unfold normalCoefficient kJet2 W WD WDD
    norm_num
    ring
  apply E.congr_of_eventuallyEq
  have J:∀ᶠ w:ℝ in 𝓝 0,s*w<1:=by
    exact (continuous_const.mul continuous_id).continuousAt.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [J] with w hw
  exact (actual_UV_jet hw).deriv

def betaδ(δ:ℝ):ℝ:=normalCoefficient (1+δ) (exponent δ) δ
def sourceδ(δ:ℝ):ℝ:=sourceCoefficient (1+δ) (exponent δ) δ
theorem actual_beta_delta_jet:Jet2 betaδ (-1/8) (-1/8) (-7/64):=by
  have S:=sTaylor
  have P:=actual_exponent_jet
  have Δ:=Jet2.idJet
  have A:=(Δ.sq).smul (9/64)
  have B:=(P.mul ((Δ.smul (-1/4)).add (Δ.sq.smul (15/16))))
  have C:=((P.mul (P.sub (Jet2.constant 1))).smul (1/2))
  have J:=(S.sq).mul ((A.sub B).add C)
  convert J using 1 <;>norm_num <;>try ring
  funext δ;unfold betaδ normalCoefficient;ring

def betaN(e:ℝ):ℝ:=normalCoefficient (replicaS e) ((1+e)/2) (replicaS e-1)
def sourceN(e:ℝ):ℝ:=sourceCoefficient (replicaS e) ((1+e)/2) (replicaS e-1)
theorem actual_beta_binding {e:ℝ}(he:0<1+e):
    betaN e=betaδ (replicaS e-1):=by
  unfold betaN betaδ
  rw [show 1+(replicaS e-1)=replicaS e by ring]
  have P:exponent (replicaS e-1)=(1+e)/2:=physical_exponent he
  rw [P]
theorem actual_beta_n_jet:Jet2 betaN (-1/8) (1/12) (-67/432):=by
  have S:=actual_s_jet
  have P:Jet2 (fun e:ℝ=>(1+e)/2) (1/2) (1/2) 0:=by
    convert Jet2.polynomial (1/2) (1/2) 0 using 1 <;>funext e <;>ring
  have Δ:=S.sub (Jet2.constant 1)
  have A:=(Δ.sq).smul (9/64)
  have B:=P.mul ((Δ.smul (-1/4)).add (Δ.sq.smul (15/16)))
  have C:=((P.mul (P.sub (Jet2.constant 1))).smul (1/2))
  have J:=(S.sq).mul ((A.sub B).add C)
  convert J using 1 <;>norm_num <;>try ring
  funext e;unfold betaN normalCoefficient;ring
theorem actual_source_n_jet:Jet2 sourceN (-1/2) 0 0:=by
  have S:=actual_s_jet
  have P:Jet2 (fun e:ℝ=>(1+e)/2) (1/2) (1/2) 0:=by
    convert Jet2.polynomial (1/2) (1/2) 0 using 1 <;>funext e <;>ring
  have Δ:=S.sub (Jet2.constant 1)
  have J:=S.mul (((Δ.smul (-1/4)).add (Δ.sq.smul (15/16))).sub P)
  convert J using 1 <;>norm_num <;>try ring
  funext e;unfold sourceN sourceCoefficient;ring

#print axioms actual_normalizable_coefficient
#print axioms actual_beta_n_jet
#print axioms actual_source_n_jet
end AdS5CFT4.Gauge.RenyiDisplacement
