import ReinasDiscos.Contactos
import ReinasLimites.Enlace
import ReinasRedes.Redes

namespace ReinasDiscos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 500
variable {n : ℕ}

open ReinasTaylor

open ReinasRedes ReinasLimites ReinasExistencia

def mismaLineaC (l : Fin 4) (p q : PuntoV n) : Prop :=
  (l.val = 0 → q.1 = p.1) ∧ (l.val = 1 → q.2 = p.2) ∧
  (l.val = 2 → (q.1 : ℤ) - q.2 = (p.1 : ℤ) - p.2) ∧
  (l.val = 3 → (q.1 : ℤ) + q.2 = (p.1 : ℤ) + p.2)

/-- Se usa la misma biyección que en las redes dobles de coste uno. -/
theorem pesoDoblePorLinea (l : Fin 4) (g : PuntoV n → PuntoV n → ℝ) :
    (∑ z ∈ indicesDoble l n, g (z.1,z.2.1) (segundaDoble l n z)) =
      ∑ p, ∑ q, if mismaLineaC l p q then g p q else 0 := by
  let emp := fun z : Fin n × Fin n × Fin n => ((z.1,z.2.1),segundaDoble l n z)
  let S := univ.filter (fun x : PuntoV n × PuntoV n => mismaLineaC l x.1 x.2)
  have h (z : Fin n × Fin n × Fin n) (hz : z ∈ indicesDoble l n) :
      mismaLineaC l (emp z).1 (emp z).2 := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := dominioDoble l n z hz
    unfold mismaLineaC emp
    exact ⟨fun t => Fin.ext (Int.ofNat_inj.mp (h₀ t)),
      fun t => Fin.ext (Int.ofNat_inj.mp (h₁ t)),h₂,h₃⟩
  calc
    _ = ∑ x ∈ S, g x.1 x.2 := by
      apply sum_bij (fun z _ => emp z)
      · exact fun z hz => mem_filter.mpr ⟨mem_univ _,h z hz⟩
      · rintro ⟨i,j,t⟩ hz ⟨u,v,s⟩ hw he
        have h₁ : (i,j) = (u,v) := congrArg Prod.fst he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
        have h₂ := (biyeccionDoble l n i j (segundaDoble l n (i,j,t))).mp (h _ hz)
        have ht : t = s := h₂.unique ⟨hz,rfl⟩ ⟨hw,(congrArg Prod.snd he).symm⟩
        rw [ht]
      · rintro ⟨p,q⟩ hp
        obtain ⟨t,⟨ht,he⟩,_⟩ := (biyeccionDoble l n p.1 p.2 q).mp (mem_filter.mp hp).2
        exact ⟨_,ht,Prod.ext rfl he⟩
      · intro _ _
        rfl
    _ = _ := by unfold S; rw [sum_filter,Fintype.sum_prod_type]

def productoC (r : Fin n → Fin n → ℝ) (p q : PuntoV n) :=
  (r p.1 p.2)^2 * (r q.1 q.2)^2

theorem dobleLeida (l : Fin 4) (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    redDoble l V n = (-9/2:ℝ) *
      (∑ p, ∑ q, if mismaLineaC l p q then productoC (V n) p q else 0)/(n:ℝ)^3 := by
  rw [← pesoDoblePorLinea l (productoC (V n)),redDoble,normalizada,mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [ReinasOperador.red,Fin.prod_univ_four]
  change (-9/2:ℝ) * (V n z.1 z.2.1 * V n z.1 z.2.1 *
    V n (segundaDoble l n z).1 (segundaDoble l n z).2 *
    V n (segundaDoble l n z).1 (segundaDoble l n z).2) = _
  simp only [productoC]
  ring

theorem todasDobles (hn : 0 < n) (V : ∀ n, Fin n → Fin n → ℝ) :
    (∑ l, redDoble l V n) = (-9/2:ℝ) * promedioContacto (productoC (V n)) := by
  have hu (p q : PuntoV n) :
      (∑ l : Fin 4, if mismaLineaC l p q then productoC (V n) p q else 0) =
      comunesV p q * productoC (V n) p q := by
    rw [Fin.sum_univ_four,cuentaContactos hn]
    have hd : ((q.1 : ℤ) - q.2 = (p.1 : ℤ) - p.2) ↔ idD q.1 q.2 = idD p.1 p.2 := by
      simp only [idD,Fin.ext_iff]
      omega
    have ha : ((q.1 : ℤ) + q.2 = (p.1 : ℤ) + p.2) ↔ idA q.1 q.2 = idA p.1 p.2 := by
      simp only [idA,Fin.ext_iff]
      omega
    have h₃ : mismaLineaC 3 p q ↔ idA q.1 q.2 = idA p.1 p.2 := by
      unfold mismaLineaC
      rw [show (3 : Fin 4).val = 3 by rfl]
      norm_num [ha]
    simp only [h₃]
    norm_num [mismaLineaC,hd,ha,add_mul,ite_mul]
  have h : (∑ l : Fin 4, ∑ p, ∑ q, if mismaLineaC l p q then productoC (V n) p q else 0) =
      ∑ p, ∑ q, comunesV p q * productoC (V n) p q := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => hu p q
  simp only [dobleLeida]
  rw [← sum_div,← mul_sum,h,promedioContacto,mul_div_assoc]

def localC (P : Perfil) (n : ℕ) :=
  (27/8:ℝ) * redUna (valores P) n + (7/2:ℝ) * ∑ l, redDoble l (valores P) n

theorem localCExplicita (hn : 0 < n) (P : Perfil) :
    localC P n =
      27 * promedioPlano (fun p : PuntoV n => (ReinasEnergia.peso P p.1 p.2)^3) -
      63/4 * promedioContacto (productoC (n:=n) (ReinasEnergia.peso P)) := by
  rw [localC,todasDobles hn]
  have he : redUna (valores P) n =
      8 * promedioPlano (fun p : PuntoV n => (ReinasEnergia.peso P p.1 p.2)^3) := by
    simp only [redUna,normalizada,ReinasOperador.red,indicesUna,casillaUna,prod_const,
      card_univ,Fintype.card_fin,valores,promedioPlano,← mul_sum,mul_div_assoc]
  rw [he]
  unfold valores
  ring

theorem planaLocalC {P : Perfil} (hp : Fisico P) : plano2 (localC P) := by
  obtain ⟨hu,hd,_,_⟩ := ReinasLimites.continuo hp
  have hs : plano2 (fun n => ∑ l, redDoble l (valores P) n) := by
    simp only [Fin.sum_univ_four]
    exact masPlanos (masPlanos (masPlanos (hd 0) (hd 1)) (hd 2)) (hd 3)
  exact masPlanos (escalaPlano (27/8) hu) (escalaPlano (7/2) hs)

theorem limiteLocalC {P : Perfil} (hp : Fisico P) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => (n:ℝ)*(localC P n-a)) atTop (𝓝 0) := by
  obtain ⟨a,_,ha⟩ := planaLocalC hp
  refine ⟨a,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := ha (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h₀
  rw [Real.dist_eq,sub_zero]
  exact (hN n hn (by omega)).trans_lt (half_lt_self hε)

/-- Las dos contribuciones que quedan cuando el núcleo es cero
reproducen exactamente la suma local. -/
theorem localSinNucleo (hn : 0 < n) (P : Perfil) :
    mediaDosV (ReinasEnergia.peso P) (0 : MatV n) -
      mediaTresV (ReinasEnergia.peso P) (0 : MatV n) = localC P n := by
  let r := fun i j : Fin n => ReinasEnergia.peso P i j
  have h₂ : mediaDosV r (0 : MatV n) =
      27 * promedioPlano (fun p : PuntoV n => (r p.1 p.2)^3) := by
    rw [mediaDosV,promedioPlano,← mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    simp [piezaDosV,entradaEscaladaV,diagonalEscaladaV,enlaceV,diagonalLeidaV,pow_succ]
  have h₃ : mediaTresV r (0 : MatV n) = 63/4 * promedioContacto (productoC r) := by
    rw [mediaTresV,promedioContacto,← mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp [piezaTresV,factorParV,entradaEscaladaV,diagonalEscaladaV,enlaceV,diagonalLeidaV,productoC]
    ring
  rw [localCExplicita hn]
  exact congrArg₂ (· - ·) h₂ h₃

theorem localDeTres (hn : 0 < n) (P : Perfil) :
    tresMediasV (ReinasEnergia.peso P) (0 : MatV n) = localC P n := by
  rw [tresMediasV,localSinNucleo hn]
  simp [mediaCuatroV,piezaCuatroV,entradaEscaladaV,enlaceV]

def perfilLocalC := limitePerfilMuestreadoV.choose

theorem fisicoLocalC : ReinasGanancia.Fisico perfilLocalC :=
  limitePerfilMuestreadoV.choose_spec.choose_spec.1.choose

def coefLocalC := (limiteLocalC fisicoLocalC).choose

/-- Retirar todas las contribuciones que sobreviven con núcleo nulo
conserva la corrección de orden constante y desplaza el término lineal. -/
def juntaNucleoC (s : ℝ) (n : ℕ) :=
  (n:ℝ)*(primeraPerfil n -
    tresMediasV (ReinasEnergia.peso perfilLocalC) (0 : MatV n) - s) +
    cuboSegundoV (corta nucleoV.J 1 n)

theorem restoNucleoC (s : ℝ) :
    Tendsto (fun n => juntaPerfil (coefLocalC+s) n - juntaNucleoC s n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(localC perfilLocalC n-coefLocalC)) atTop (𝓝 0) :=
    (limiteLocalC fisicoLocalC).choose_spec
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold juntaPerfil juntaNucleoC
  rw [localDeTres (show 0 < n by omega)]
  ring

theorem juntaNucleoIff (s b : ℝ) :
    Tendsto (juntaPerfil (coefLocalC+s)) atTop (𝓝 b) ↔
      Tendsto (juntaNucleoC s) atTop (𝓝 b) := by
  constructor
  · intro h
    have h' := h.sub (restoNucleoC s)
    rw [sub_zero] at h'
    exact h'.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have h' := (restoNucleoC s).add h
    rw [zero_add] at h'
    exact h'.congr' (Eventually.of_forall (by intro n; ring))

end
end ReinasDiscos
