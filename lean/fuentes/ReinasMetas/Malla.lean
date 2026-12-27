import ReinasDiscos

namespace ReinasMetas.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasMascara ReinasPaso ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
variable {n : ℕ}

/-- El margen se lleva por línea, incluyendo todos sus puntos incidentes. -/
def margen (r : Fin n → Fin n → ℝ) (j : LineasD n) :=
  (1/(n:ℝ))*(∑ q : PuntoV n, if j ∈ soportePuntoV q then (r q.1 q.2)^2 else 0)

def accion (X : MatV n) (m : LineasD n → ℝ) (p : PuntoV n) :=
  ∑ i ∈ soportePuntoV p, ∑ j, X i j * m j

def mediaLineas (r : Fin n → Fin n → ℝ) (X : MatV n) (m : LineasD n → ℝ) :=
  promedioPlano fun p => 3 * factorParV r X p (9/2) * accion X m p

/-- Intercambio exacto de la segunda casilla y las líneas. La matriz
conserva el orden de sus dos índices y puede tener ambos signos. -/
theorem cargaLinea (r : Fin n → Fin n → ℝ) (X : MatV n) (i : LineasD n) :
    (∑ j, X i j * margen r j) = (1/(n:ℝ)) *
      ∑ q : PuntoV n, (∑ j ∈ soportePuntoV q, X i j) * (r q.1 q.2)^2 := by
  simp only [margen,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem accionMargen (r : Fin n → Fin n → ℝ) (X : MatV n) (p : PuntoV n) :
    accion X (margen r) p = (1/(n:ℝ)) *
      ∑ q : PuntoV n, enlaceV X (atomoCeldaV p) (atomoCeldaV q) * (r q.1 q.2)^2 := by
  simp only [accion,cargaLinea]
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul]
  rfl

theorem mediaCuatroPorLineas (hn : 0 < n) (r : Fin n → Fin n → ℝ) (X : MatV n) :
    mediaCuatroV r X = mediaLineas r X (margen r) := by
  have hp : (0:ℝ) < n := by positivity
  rw [mediaCuatroV,mediaLineas,promedioPlano,sum_div,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [accionMargen,mul_sum,mul_sum,sum_div,sum_div]
  refine sum_congr rfl fun q _ => ?_
  unfold piezaCuatroV entradaEscaladaV
  field_simp
  ring

theorem costeLinea {X : MatV n} {m t : LineasD n → ℝ} {C δ : ℝ}
    (hX : Filas X C) (hd : 0 ≤ δ) (h : ∀ j, |m j - t j| ≤ δ) (i : LineasD n) :
    |(∑ j, X i j * m j) - ∑ j, X i j * t j| ≤ C * δ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hX i) hd)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem costeAccion {X : MatV n} {m t : LineasD n → ℝ} {C δ : ℝ}
    (hX : Filas X C) (hd : 0 ≤ δ) (h : ∀ j, |m j - t j| ≤ δ) (p : PuntoV n) :
    |accion X m p - accion X t p| ≤ 4 * (C * δ) := by
  have hc : (soportePuntoV p).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  rw [accion,accion,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    costeLinea hX hd h i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,hc]
  norm_num

theorem costeMediaLineas (hn : 0 < n) {r : Fin n → Fin n → ℝ} {X : MatV n}
    {t : LineasD n → ℝ} {B C D : ℝ}
    (hb : ∀ p, |factorParV r X p (9/2)| ≤ B)
    (hX : Filas X C) (hd : 0 ≤ D) (h : ∀ j, |margen r j - t j| ≤ D/(n:ℝ)^2) :
    |mediaCuatroV r X - mediaLineas r X t| ≤ 12*B*C*D/(n:ℝ)^2 := by
  have he (p : PuntoV n) : |3 * factorParV r X p (9/2)| ≤ 3*B := by
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    exact mul_le_mul_of_nonneg_left (hb p) (by norm_num)
  rw [mediaCuatroPorLineas hn]
  exact (precioMargen hn he (costeAccion hX (by positivity) h)).trans_eq (by ring)

/-- El código usa los índices enteros de las líneas.
    Las dos hojas de cada familia oblicua usan la misma área. -/
def areaCodigo (P : Perfil) (n k : ℕ) :=
  if k < n then filaC P (((k:ℝ)+1/2)/n)
  else if k < 2*n then columnaC P ((((k-n:ℕ):ℝ)+1/2)/n)
  else if k < 4*n then diferenciaC P (((k-2*n:ℕ):ℝ)/n-1)
  else sumaC P (((k-4*n:ℕ):ℝ)/n)

def areas (P : Perfil) (j : LineasD n) :=
  areaCodigo (perfilPot P 2) n (enumera (raiz n) j)

theorem codigoMenor (_hn : 0 < n) (j : LineasD n) :
    enumera (raiz n) j < 6*n := by
  have ht : enumera (raiz n) j ∈ raiz n := ((raiz n).equivFin.symm j).property
  have hs : raiz n ⊆ range (6*n) := by
    rw [raiz,fm_vivasRaiz]
    exact fun _ h => (mem_sdiff.mp h).1
  exact mem_range.mp (hs ht)

theorem margenPorCodigo (P : Perfil) (j : LineasD n) :
    margen (ReinasEnergia.peso P) j = (1/(n:ℝ)) *
      ∑ q : PuntoV n, if enumera (raiz n) j ∈ cuatro q.1 q.2 then
        ReinasEnergia.peso (perfilPot P 2) q.1 q.2 else 0 := by
  simp only [margen,soportePuntoV,reduce_mem,soporteCeldaV,pesoPot]

theorem aproximaCodigo (hn : 0 < n) {P : Perfil} {D : ℝ}
    (h : ReglaRectas P D) (k : ℕ) (hk : k < 6*n) :
    |(1/(n:ℝ)) * (∑ q : PuntoV n, if k ∈ cuatro q.1 q.2 then
        ReinasEnergia.peso P q.1 q.2 else 0) - areaCodigo P n k| ≤ D/(n:ℝ)^2 := by
  unfold areaCodigo
  by_cases h₀ : k < n
  · rw [if_pos h₀]
    let i : Fin n := ⟨k,h₀⟩
    have he (q : PuntoV n) : k ∈ cuatro q.1 q.2 ↔ q.1 = i := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff,i]
      omega
    simp only [he,Fintype.sum_prod_type]
    rw [sum_comm]
    simpa [medio,ReinasEnergia.peso,campoM,i] using (reglaFila h hn (marCentro i))
  rw [if_neg h₀]
  by_cases h₁ : k < 2*n
  · rw [if_pos h₁]
    let j : Fin n := ⟨k-n,by omega⟩
    have he (q : PuntoV n) : k ∈ cuatro q.1 q.2 ↔ q.2 = j := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff,j]
      omega
    simp only [he,Fintype.sum_prod_type]
    simpa [medio,ReinasEnergia.peso,campoM,j] using (reglaColumna h hn (marCentro j))
  rw [if_neg h₁]
  by_cases h₂ : k < 4*n
  · rw [if_pos h₂]
    let i : Fin (2*n) := ⟨k-2*n,by omega⟩
    have he (q : PuntoV n) : k ∈ cuatro q.1 q.2 ↔ idD q.1 q.2 = i := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff,i]
      omega
    simp only [he,Fintype.sum_prod_type]
    exact reglaDiferencia h hn i
  · rw [if_neg h₂]
    let i : Fin (2*n) := ⟨k-4*n,by omega⟩
    have he (q : PuntoV n) : k ∈ cuatro q.1 q.2 ↔ idA q.1 q.2 = i := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff,i]
      omega
    simp only [he,Fintype.sum_prod_type]
    exact reglaSuma h hn i

theorem errorAreas (hn : 0 < n) {P : Perfil} {D : ℝ}
    (h : ReglaRectas (perfilPot P 2) D) (j : LineasD n) :
    |margen (ReinasEnergia.peso P) j - areas P j| ≤ D/(n:ℝ)^2 := by
  rw [margenPorCodigo,areas]
  exact aproximaCodigo hn h _ (codigoMenor hn j)

def cuatroIntegrada (P : Perfil) (X : MatV n) :=
  mediaLineas (ReinasEnergia.peso P) X (areas P)

theorem errorIntegrada (hn : 0 < n) {P : Perfil} {X : MatV n} {B C D : ℝ}
    (hb : ∀ p, |factorParV (ReinasEnergia.peso P) X p (9/2)| ≤ B)
    (hX : Filas X C) (hd : 0 ≤ D) (h : ReglaRectas (perfilPot P 2) D) :
    |mediaCuatroV (ReinasEnergia.peso P) X - cuatroIntegrada P X| ≤
       12*B*C*D/(n:ℝ)^2 :=
  costeMediaLineas hn hb hX hd (errorAreas hn h)

end
end ReinasMetas.Malla
