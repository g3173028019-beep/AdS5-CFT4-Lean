import AdS5CFT4.Protected.MaxwellSourceEquation
/-! An exact massive-vector mode is obtained from the original massless
one-form by the position-dependent scalar (z/Q)^n, with Δ=n+3.
Derive its curl; the additional derivative terms are indispensable
and change the Maxwell prefactor 2 to n+2. No radial equation alone
is used to specify a boundary-to-bulk solution. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ProcaSource
open Real Filter VectorExchange MaxwellSource
open scoped Topology
def scale(n:ℕ)(p a:V):ℝ:=(p 0/Q p a)^n
def source(n:ℕ)(C:ℝ)(a:V)(i:Five)(p:V)(m:Five):ℝ:=scale n p a*MaxwellSource.source C a i p m
def curl(n:ℕ)(C:ℝ)(a:V)(i:Five)(p:V)(m j:Five):ℝ:=
 dir (fun x=>source n C a i x j) p m-dir (fun x=>source n C a i x m) p j
def flux(n:ℕ)(C:ℝ)(a:V)(i:Five)(p:V)(m j:Five):ℝ:=
 ((n:ℝ)+2)/2*scale n p a*fluxDensity C a i p m j
def logarithmic(n:ℕ)(p a:V)(m:Five):ℝ:=(n:ℝ)*(del m 0/p 0-2*(p m-a m)/Q p a)
lemma scaleD(n:ℕ){p a:V}(hz:0<p 0)(ha:a 0=0)(m:Five):
 HasDerivAt (fun t=>scale n (seg p m t) a) (scale n p a*logarithmic n p a m) 0:=by
 have d:=qpos hz ha
 have H:=((pD p m 0).div (qD p a m) (by simpa using d.ne')).pow n
 convert H using 1
 · funext t;rfl
 · simp only [Pi.div_apply,seg0,scale,logarithmic,del_symm m 0]
   cases n with
   | zero=>simp
   | succ n=>push_cast;simp only [Nat.succ_sub_one,pow_succ];field_simp [d.ne',hz.ne'] <;>ring
lemma source_diff {p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ)(i m j:Five):
 DifferentiableAt ℝ (fun t=>MaxwellSource.source C a i (seg p m t) j) 0:=by
 unfold MaxwellSource.source num
 have h:Q (seg p m 0) a≠0:=by rw [seg0];exact (qpos hz ha).ne'
 try simp only [Pi.sub_apply]
 simp_rw [qseg];unfold seg
 have d:Q p a≠0:=(qpos hz ha).ne'
 fun_prop (disch:= first | simpa using pow_ne_zero 4 d | simpa using d)
lemma flux_diff {p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ)(i m j:Five):
 DifferentiableAt ℝ (fun t=>fluxDensity C a i (seg p m t) m j) 0:=by
 unfold fluxDensity numerF det2 y0 mix
 have h:Q (seg p m 0) a≠0:=by rw [seg0];exact (qpos hz ha).ne'
 try simp only [Pi.sub_apply]
 simp_rw [qseg];unfold seg
 have d:Q p a≠0:=(qpos hz ha).ne'
 fun_prop (disch:= first | simpa using pow_ne_zero 4 d | simpa using d)
lemma curl_product(n:ℕ){p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ)(i m j:Five):
 curl n C a i p m j=scale n p a*(MaxwellSource.curl C a i p m j+
 logarithmic n p a m*MaxwellSource.source C a i p j-
 logarithmic n p a j*MaxwellSource.source C a i p m):=by
 have A:dir (fun x=>source n C a i x j) p m=
    scale n p a*logarithmic n p a m*MaxwellSource.source C a i p j+
      scale n p a*dir (fun x=>MaxwellSource.source C a i x j) p m:=by
   unfold dir source
   have H:=((scaleD n hz ha m).mul (source_diff hz ha C i m j).hasDerivAt).deriv
   have E:(fun s=>scale n (seg p m s) a*MaxwellSource.source C a i (seg p m s) j)=
      (fun t=>scale n (seg p m t) a)*(fun t=>MaxwellSource.source C a i (seg p m t) j):=by funext t;rfl
   rw [E];simpa only [seg0] using H
 have B:dir (fun x=>source n C a i x m) p j=
    scale n p a*logarithmic n p a j*MaxwellSource.source C a i p m+
      scale n p a*dir (fun x=>MaxwellSource.source C a i x m) p j:=by
   unfold dir source
   have H:=((scaleD n hz ha j).mul (source_diff hz ha C i j m).hasDerivAt).deriv
   have E:(fun s=>scale n (seg p j s) a*MaxwellSource.source C a i (seg p j s) m)=
      (fun t=>scale n (seg p j t) a)*(fun t=>MaxwellSource.source C a i (seg p j t) m):=by funext t;rfl
   rw [E];simpa only [seg0] using H
 rw [curl,A,B,MaxwellSource.curl];ring
theorem measured_curl(n:ℕ){p a:V}(hz:0<p 0)(ha:a 0=0)(C:ℝ)(i m j:Five):
 curl n C a i p m j/p 0=flux n C a i p m j:=by
 have e:=MaxwellSource.measured_curl hz ha C i m j
 have d:=qpos hz ha
 have e':MaxwellSource.curl C a i p m j=p 0*fluxDensity C a i p m j:=by field_simp [hz.ne'] at e;linarith
 rw [curl_product n hz ha,e']
 unfold flux logarithmic MaxwellSource.source fluxDensity numerF num det2 y0 mix
 simp only [Pi.sub_apply,del_symm m 0,del_symm j 0]
 field_simp [hz.ne',d.ne'] <;>ring
end AdS5CFT4.Protected.Witten.ProcaSource
#print axioms AdS5CFT4.Protected.Witten.ProcaSource.measured_curl
